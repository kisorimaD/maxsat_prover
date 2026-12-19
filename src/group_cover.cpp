#include "cover_problem.h"
#include "group_cover.h"
#include "cnf.h"

#include <algorithm>
#include <iterator>
#include <map>
#include <stdexcept>

namespace {
struct GroupPrice {
    weighted::Cost weight;
    std::size_t nodes = 0;

    bool operator<(const GroupPrice &b) const
    {
        return weight < b.weight || (!(b.weight < weight) && nodes < b.nodes);
    }

    GroupPrice operator+(const GroupPrice &b) const
    {
        return {weight + b.weight, nodes + b.nodes};
    }
};
} // namespace

void enumerate_substitution_groups(
    int variable_count,
    const std::function<void(const std::vector<int>&)> &visit)
{
    if (variable_count < 0 || variable_count > weighted::MAX_GROUP_VARIABLES)
        throw std::invalid_argument("unsupported substitution variable count");
    std::vector<int> columns(variable_count);
    std::function<void(int, int)> generate = [&](int column, int free_count) {
        if (column == variable_count)
        {
            std::vector<int> rows;
            for (int values = 0; values < (1 << free_count); ++values)
            {
                int row = 0;
                for (int j = 0; j < variable_count; ++j)
                {
                    int code = columns[j];
                    bool value = code == -2 ||
                        (code >= 0 && (((values >> (code / 2)) & 1) ^ (code & 1)));
                    if (value) row |= 1 << j;
                }
                rows.push_back(row);
            }
            std::sort(rows.begin(), rows.end());
            visit(rows);
            return;
        }
        // Constants, then either polarity of an earlier representative.
        for (int code = -2; code < 2 * free_count; ++code)
        {
            columns[column] = code;
            generate(column + 1, free_count);
        }
        // Name a new free variable by its first occurrence, with positive sign.
        // This removes all permutations and sign renamings of representatives.
        columns[column] = 2 * free_count;
        generate(column + 1, free_count + 1);
    };
    generate(0, 0);
}

std::optional<GroupCover> minimum_group_cover(int assignment_count,
                                              const std::vector<WeightedGroup> &candidates)
{
    if (assignment_count < 0)
        throw std::invalid_argument("invalid cover size");
    std::vector<cover::Candidate<GroupPrice>> choices;
    for (int i = 0; i < (int)candidates.size(); ++i)
    {
        cover::RowSet rows(assignment_count);
        for (int row : candidates[i].coverage)
        {
            if (row < 0 || row >= assignment_count)
                throw std::invalid_argument("group coverage outside assignment universe");
            rows.set(row);
        }
        choices.push_back({std::move(rows), {candidates[i].weight, candidates[i].nodes}, i});
    }
    auto best = cover::minimum(assignment_count, choices);
    if (!best) return std::nullopt;
    return GroupCover{best->price.weight, std::move(best->actions)};
}

std::vector<ScenarioCover> pareto_group_covers(int rows, std::size_t scenarios,
                                               const std::vector<ScenarioGroup> &actions)
{
    using Frontier = std::vector<ScenarioCover>;
    using Rows = std::vector<int>;
    if (rows < 0 || !scenarios) throw std::invalid_argument("invalid scenario universe");
    auto dominates = [&](const ScenarioCover &a, const ScenarioCover &b) {
        for (std::size_t i = 0; i < scenarios; ++i)
            if (b.costs[i] < a.costs[i]) return false;
        return true;
    };
    auto insert = [&](Frontier &frontier, ScenarioCover candidate) {
        for (const auto &old : frontier)
            if (dominates(old, candidate)) return;
        frontier.erase(std::remove_if(frontier.begin(), frontier.end(),
                       [&](const auto &old) { return dominates(candidate, old); }), frontier.end());
        frontier.push_back(std::move(candidate));
    };

    std::map<Rows, Frontier> masks;
    for (std::size_t i = 0; i < actions.size(); ++i)
    {
        const auto &action = actions[i];
        if (action.costs.size() != scenarios) throw std::invalid_argument("scenario dimension");
        for (const auto &cost : action.costs)
            if (cost < 0) throw std::invalid_argument("negative scenario cost");
        Rows mask = action.coverage;
        std::sort(mask.begin(), mask.end());
        mask.erase(std::unique(mask.begin(), mask.end()), mask.end());
        if (mask.empty()) continue;
        if (mask.front() < 0 || mask.back() >= rows) throw std::invalid_argument("invalid cover row");
        insert(masks[mask], {action.costs, {static_cast<int>(i)}});
    }
    std::vector<std::vector<const Rows *>> covering(rows);
    for (const auto &[mask, choices] : masks)
        for (int row : mask) covering[row].push_back(&mask);

    // All coefficients and candidates are fixed for the lifetime of memo.
    std::map<Rows, Frontier> memo;
    memo[{}] = {{std::vector<weighted::Rational>(scenarios), {}}};
    std::function<const Frontier &(const Rows &)> solve = [&](const Rows &remaining) -> const Frontier & {
        auto [it, fresh] = memo.try_emplace(remaining);
        auto &result = it->second;
        if (!fresh) return result;
        int row = *std::min_element(remaining.begin(), remaining.end(), [&](int a, int b) {
            return covering[a].size() < covering[b].size();
        });
        for (const auto *mask : covering[row])
        {
            Rows next;
            std::set_difference(remaining.begin(), remaining.end(), mask->begin(), mask->end(),
                                std::back_inserter(next));
            for (const auto &tail : solve(next))
                for (const auto &action : masks.at(*mask))
                {
                    auto choice = tail;
                    choice.groups.push_back(action.groups.front());
                    for (std::size_t i = 0; i < scenarios; ++i) choice.costs[i] += action.costs[i];
                    insert(result, std::move(choice));
                }
        }
        return result;
    };
    Rows universe;
    for (int i = 0; i < rows; ++i) universe.push_back(i);
    return solve(universe);
}
