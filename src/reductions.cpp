#include "block.h"

#include <algorithm>
#include <climits>
#include <set>
#include <stdexcept>

#include <cstdlib>

namespace weighted {
Transition resolve11(const Formula &formula, int pivot, const Clause &a, const Clause &b)
{
    Formula residual{{}, formula.next_id + 1};
    for (const auto &clause : formula.clauses)
        if (clause.id != a.id && clause.id != b.id) residual.clauses.push_back(clause);

    Clause joined{formula.next_id, {}, {}, extremum(Weight::minimum, a.weight, b.weight)};
    std::map<Id, bool> tails;
    for (const auto *clause : {&a, &b})
    {
        for (int lit : clause->literals)
            if (std::abs(lit) != pivot) joined.literals.push_back(lit);
        for (const auto &tail : clause->tails)
            tails[tail.id] |= tail.nonempty;
    }
    for (const auto &[id, nonempty] : tails) joined.tails.push_back({id, nonempty});
    residual.clauses.push_back(std::move(joined));
    auto result = normalize(residual);
    result.decrease = formula.clauses.size() - result.residual.clauses.size();
    result.offset = add({extremum(Weight::maximum, a.weight, b.weight), std::move(result.offset)});
    return result;
}

std::optional<Reduction> reduce_first(const Formula &formula)
{
    const auto stats = occurrences(formula);
    for (const auto &[id, occ] : stats)
        if (occ.positive.empty() || occ.negative.empty())
        {
            int lit = occ.positive.empty() ? -id : id;
            return Reduction{"pure", lit, assign(formula, {lit})};
        }
    for (const auto &[id, occ] : stats)
        if (occ.positive.size() == 1 && occ.negative.size() == 1)
            return Reduction{"resolve11", id, resolve11(formula, id, *occ.positive[0], *occ.negative[0])};
    return std::nullopt;
}

namespace {
struct Pattern {
    std::string head;
    std::vector<std::size_t> slots;
};
const std::map<std::string, std::vector<Pattern>> catalog{
#include "fold.inc"
};

bool contains(const Clause &c, int lit)
{
    return std::find(c.literals.begin(), c.literals.end(), lit) != c.literals.end();
}

std::pair<std::size_t, std::size_t> rank(const Formula &formula)
{
    std::size_t count = 0;
    for (const auto &c : formula.clauses) count += c.literals.size();
    return {formula.clauses.size(), count};
}
} // namespace

std::vector<Fold> fold_candidates(const Formula &formula)
{
    auto stats = occurrences(formula);
    std::set<int> eligible;
    for (const auto &[id, occ] : stats)
    {
        auto degree = occ.positive.size() + occ.negative.size();
        if (!occ.positive.empty() && !occ.negative.empty() && degree >= 3 && degree <= 5)
            eligible.insert(id);
    }
    std::set<std::pair<int, int>> pairs;
    for (const auto &c : formula.clauses)
        for (int a : c.literals)
            if (eligible.count(std::abs(a)))
                for (int b : c.literals)
                    if (std::abs(a) < std::abs(b) && eligible.count(std::abs(b)))
                        pairs.emplace(std::abs(a), std::abs(b));

    std::vector<Fold> result;
    for (auto [x, y] : pairs)
    {
        Fold fold{extract_block(formula, x, y), {}};
        auto it = catalog.find(fold.block.key);
        if (it == catalog.end()) continue;
        int fresh = stats.rbegin()->first;
        int selectors[2]{};
        for (const auto &pattern : it->second)
        {
            OutputGroup group;
            for (int i = 0; i < 2; ++i)
                if (pattern.head[i] != '0')
                {
                    if (!selectors[i])
                    {
                        if (fresh == INT_MAX) throw std::overflow_error("selector ID exhausted");
                        selectors[i] = ++fresh;
                    }
                    group.head.push_back(pattern.head[i] == '+' ? selectors[i] : -selectors[i]);
                }
            for (auto slot : pattern.slots)
                group.ids.push_back(fold.block.rows.at(slot).remainder.id);
            fold.groups.push_back(std::move(group));
        }
        result.push_back(std::move(fold));
    }
    return result;
}

Transition apply_fold(const Formula &formula, const Fold &fold)
{
    Formula next{{}, formula.next_id};
    std::map<Id, const Clause *> remaining;
    // Candidates are scoped to one state. Recheck all positions before
    // using the slot mapping, including occurrences outside the old block.
    auto current = extract_block(formula, fold.block.x, fold.block.y);
    if (current.key != fold.block.key) throw std::invalid_argument("stale fold block");
    for (std::size_t i = 0; i < current.rows.size(); ++i)
    {
        const auto &row = current.rows[i];
        if (row.remainder.id != fold.block.rows[i].remainder.id || row.signs != fold.block.rows[i].signs)
            throw std::invalid_argument("stale fold mapping");
        remaining.emplace(row.remainder.id, &row.remainder);
    }
    const auto occupied = occurrences(formula);
    for (const auto &clause : formula.clauses)
        if (!remaining.count(clause.id)) next.clauses.push_back(clause);

    std::vector<Weight> offset;
    for (const auto &group : fold.groups)
    {
        for (int lit : group.head)
            if (!lit || occupied.count(std::abs(lit))) throw std::invalid_argument("occupied selector");
        Clause merged{next.next_id++, group.head, {}, {}};
        std::map<Id, bool> tails;
        bool first = true;
        for (Id id : group.ids)
        {
            const auto &c = *remaining.at(id);
            remaining.erase(id);
            merged.literals.insert(merged.literals.end(), c.literals.begin(), c.literals.end());
            for (auto tail : c.tails) tails[tail.id] |= tail.nonempty;
            if (first) merged.weight = c.weight;
            else
            {
                offset.push_back(extremum(Weight::maximum, merged.weight, c.weight));
                merged.weight = extremum(Weight::minimum, merged.weight, c.weight);
            }
            first = false;
        }
        if (first) throw std::invalid_argument("empty fold group");
        for (auto [id, nonempty] : tails) merged.tails.push_back({id, nonempty});
        next.clauses.push_back(std::move(merged));
    }
    for (const auto &[id, c] : remaining) offset.push_back(c->weight);
    auto step = normalize(next);
    offset.push_back(std::move(step.offset));
    step.offset = add(std::move(offset));
    step.decrease = formula.clauses.size() - step.residual.clauses.size();
    return step;
}

std::vector<Guard> guard_candidates(const Formula &formula)
{
    const auto stats = occurrences(formula);
    std::vector<Guard> result;
    for (const auto &clause : formula.clauses)
        for (int x : clause.literals)
            for (int lit : clause.literals)
            {
                int y = std::abs(lit);
                if (std::abs(x) == y) continue;
                const auto &occ = stats.at(y);
                auto guarded = [x](const Clause *c) { return contains(*c, x); };
                if (std::all_of(occ.positive.begin(), occ.positive.end(), guarded) &&
                    std::all_of(occ.negative.begin(), occ.negative.end(), guarded))
                    result.push_back({x, y, clause.id});
            }
    return result;
}

Transition guard_delete(const Formula &formula, Guard guard)
{
    const auto [x, y, id] = guard;
    if (y <= 0 || !x || std::abs(x) == y) throw std::invalid_argument("invalid guard");
    Transition step{formula, {}, 0};
    bool found = false;
    for (auto &c : step.residual.clauses)
        if (contains(c, y) || contains(c, -y))
        {
            auto pos = std::find(c.literals.begin(), c.literals.end(), x);
            if (pos == c.literals.end()) throw std::invalid_argument("unguarded occurrence");
            if (c.id == id)
            {
                c.literals.erase(pos);
                found = true;
            }
        }
    if (!found) throw std::invalid_argument("missing guarded clause");
    return step;
}

bool admissible(const Formula &before, const Transition &step, const Measure &measure)
{
    return rank(step.residual) < rank(before) && measure(step.residual) <= measure(before);
}
} // namespace weighted
