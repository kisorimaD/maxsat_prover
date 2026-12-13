#include "group_cover.h"
#include "cnf.h"

#include <algorithm>
#include <iterator>
#include <map>
#include <stdexcept>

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
    using weighted::Cost;
    if (assignment_count < 0)
        throw std::invalid_argument("invalid cover size");
    std::vector<std::vector<int>> covers(candidates.size());
    // Equal coverage needs only its cheapest group, irrespective of its image.
    std::map<std::vector<int>, int> best_for_coverage;
    for (int i = 0; i < (int)candidates.size(); ++i)
    {
        if (candidates[i].weight < Cost{})
            throw std::invalid_argument("group cost must be nonnegative");
        covers[i] = candidates[i].coverage;
        std::sort(covers[i].begin(), covers[i].end());
        covers[i].erase(std::unique(covers[i].begin(), covers[i].end()), covers[i].end());
        for (int row : covers[i])
            if (row < 0 || row >= assignment_count)
                throw std::invalid_argument("group coverage outside assignment universe");
        if (covers[i].empty()) continue;
        auto [it, inserted] = best_for_coverage.emplace(covers[i], i);
        if (!inserted && candidates[i].weight < candidates[it->second].weight)
            it->second = i;
    }
    std::vector<std::vector<int>> covering(assignment_count);
    for (const auto &[rows, candidate] : best_for_coverage)
        for (int row : rows) covering[row].push_back(candidate);

    struct Entry { std::optional<Cost> weight; int choice = -1; };
    std::map<std::vector<int>, Entry> memo;
    auto remove_covered = [&](const std::vector<int> &remaining, int group) {
        std::vector<int> next;
        std::set_difference(remaining.begin(), remaining.end(),
                            covers[group].begin(), covers[group].end(),
                            std::back_inserter(next));
        return next;
    };
    std::function<std::optional<Cost>(const std::vector<int>&)> solve =
        [&](const std::vector<int> &remaining) -> std::optional<Cost> {
        if (remaining.empty()) return Cost{};
        auto existing = memo.find(remaining);
        if (existing != memo.end()) return existing->second.weight;
        Entry best;
        // Every cover contains a group covering the first uncovered row.
        // Each transition removes that row, so overlap cannot create a cycle.
        for (int group : covering[remaining.front()])
        {
            auto next = remove_covered(remaining, group);
            auto tail = solve(next);
            if (!tail) continue;
            Cost weight = candidates[group].weight + *tail;
            if (!best.weight || weight < *best.weight) best = {std::move(weight), group};
        }
        memo.emplace(remaining, best);
        return best.weight;
    };
    std::vector<int> remaining;
    for (int i = 0; i < assignment_count; ++i) remaining.push_back(i);
    auto weight = solve(remaining);
    if (!weight) return std::nullopt;
    GroupCover result{std::move(*weight), {}};
    while (!remaining.empty())
    {
        int choice = memo.at(remaining).choice;
        result.groups.push_back(choice);
        remaining = remove_covered(remaining, choice);
    }
    return result;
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
