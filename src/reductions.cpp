#include "cnf.h"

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
} // namespace weighted
