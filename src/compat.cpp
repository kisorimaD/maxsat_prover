#include "residual_search.h"

#include <algorithm>

namespace weighted {
Proof search(const TemplateCase &item, const CostTable &costs, unsigned depth, bool folds)
{
    const auto &formula = item.formula;
    return search_seeded(formula, costs, depth, folds, 1, item.balanced ? nullptr : &formula.clauses.at(2));
}

std::vector<TemplateCase> baseline_cases()
{
    std::vector<TemplateCase> result{{true, 0, {}, root_formula(2, 2, false)}};
    // After strict cases and (2,2) are excluded every variable has type
    // (2,1) in some orientation. Expose one literal of the rare clause as y.
    // The remaining occurrences of y can be in either x-clause or outside.
    for (int positive : {1, 2})
        for (int first : {-1, 0, 1})
            for (int second : {-1, 0, 1})
            {
                std::vector<int> placements{first, second};
                int p = 1 + std::count(placements.begin(), placements.end(), 1);
                int n = std::count(placements.begin(), placements.end(), -1);
                if (p > positive || n > 3 - positive) continue;
                Formula formula;
                for (int role : placements)
                    add_input(formula, role ? std::vector<int>{1, role * 2} : std::vector<int>{1});
                add_input(formula, {-1, 2});
                for (; p < positive; ++p) add_input(formula, {2});
                for (; n < 3 - positive; ++n) add_input(formula, {-2});
                result.push_back({false, positive, std::move(placements), std::move(formula)});
            }
    return result;
}
void refine_balanced_tail(const Formula &formula, std::size_t clause_index, int variable,
                          const std::function<void(const TailChoice &, Formula)> &visit)
{
    refine_tail(formula, clause_index, variable, {{1, 2}, {2, 1}, {2, 2}}, visit);
}
} // namespace weighted
