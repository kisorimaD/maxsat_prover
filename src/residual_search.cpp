#include "residual_search.h"
#include "group_cover.h"

#include <algorithm>
#include <cstdlib>
#include <stdexcept>

namespace weighted {
namespace {
cpp_int decimal(const std::string &text)
{
    if (text.empty() || text.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected a decimal integer");
    cpp_int result = 0;
    for (char c : text) result = result * 10 + (c - '0');
    return result;
}
} // namespace

Target parse_target(const std::string &text)
{
    if (text == "sqrt2") return {};
    auto slash = text.find('/');
    cpp_int num, den = 1;
    if (slash != std::string::npos)
    {
        num = decimal(text.substr(0, slash));
        den = decimal(text.substr(slash + 1));
    }
    else if (auto dot = text.find('.'); dot != std::string::npos)
    {
        num = decimal(text.substr(0, dot));
        auto fractional = text.substr(dot + 1);
        auto tail = decimal(fractional);
        for (std::size_t i = 0; i < fractional.size(); ++i) den *= 10;
        num = num * den + tail;
    }
    else num = decimal(text);
    if (den <= 0 || num <= den) throw std::invalid_argument("target must be greater than one");
    return {false, std::move(num), std::move(den)};
}

bool operator<(const Cost &left, const Cost &right)
{
    cpp_int a = left.a - right.a, b = left.b - right.b;
    if (a == 0) return b < 0;
    if (b == 0 || (a < 0) == (b < 0)) return a < 0;
    if (a < 0) return a * a > 2 * b * b;
    return a * a < 2 * b * b;
}

Cost operator+(const Cost &left, const Cost &right)
{
    return {left.a + right.a, left.b + right.b};
}

CostTable::CostTable(const Target &target, std::size_t m) : terms(m + 1)
{
    if (target.sqrt2)
    {
        auto power = (m + 1) / 2;
        for (std::size_t d = 0; d <= m; ++d)
        {
            cpp_int coefficient = cpp_int(1) << (power - (d + 1) / 2);
            terms[d] = d % 2 ? Cost{0, coefficient} : Cost{coefficient, 0};
        }
    }
    else if (target.use_measure)
    {
        // Cache q^-d in common units for this search only.
        const Rational q(target.numerator, target.denominator);
        const auto scale = power(Rational(q.numerator()), m);
        for (std::size_t d = 0; d <= m; ++d)
        {
            auto value = evaluate(from_vector({d}), {q}) * scale;
            if (value.denominator() != 1) throw std::logic_error("inexact cost table");
            terms[d].a = value.numerator();
        }
    }
    else
    {
        cpp_int value = 1;
        for (std::size_t d = 0; d < m; ++d) value *= target.numerator;
        for (std::size_t d = 0; d <= m; ++d)
        {
            terms[d].a = value;
            if (d < m) value = (value / target.numerator) * target.denominator;
        }
    }
}

Cost CostTable::weight(const Vector &vector, std::size_t accumulated) const
{
    Cost result;
    for (auto decrease : vector) result = result + terms.at(accumulated + decrease);
    return result;
}

Cost CostTable::price(const Proof &proof, std::size_t parent_m) const
{
    if (proof.kind == "call") return terms.at(parent_m - proof.formula.clauses.size());
    Cost result;
    for (const auto &alt : proof.alternatives)
        result = result + price(*alt.proof, parent_m);
    return result;
}

bool CostTable::accepts(const Vector &vector) const
{
    return !vector.empty() && std::all_of(vector.begin(), vector.end(), [](auto d) { return d > 0; }) &&
           !(terms[0] < weight(vector));
}

namespace {
std::vector<Transition> branch(const Formula &formula, int pivot, const Clause *minority)
{
    std::vector<int> right{-pivot};
    if (minority)
        for (int lit : minority->literals)
            if (lit != -pivot) right.push_back(-lit);
    // If any explicit literal of D is true, the pivot can be flipped into
    // the left branch without a loss. An opaque part of D remains unchanged.
    return {assign(formula, {pivot}), assign(formula, right)};
}

class Search {
    const CostTable &costs;
    bool try_tail_subsets;
    bool grouped;
    bool folds;

    static Proof node(const char *kind, const Formula &formula, int pivot = 0)
    {
        return {kind, formula, pivot, {}, {}};
    }

    Alternative descend(Transition step, unsigned depth, std::vector<int> rows = {}) const
    {
        return {std::move(step.offset), step.decrease, std::move(rows),
                std::make_shared<Proof>(continue_on(step.residual, depth))};
    }

    Proof reduction(const char *rule, const Formula &formula, int pivot,
                    Transition step, unsigned depth) const
    {
        Proof result = node(rule, formula, pivot);
        result.alternatives.push_back(descend(std::move(step), depth));
        return result;
    }

    Proof branching(const Formula &formula, int pivot, const Clause *minority, unsigned depth) const
    {
        Proof result = node(minority ? "minority" : "branch", formula, pivot);
        for (auto &step : branch(formula, pivot, minority))
            result.alternatives.push_back(descend(std::move(step), depth));
        return result;
    }

    void minority_candidates(const Formula &formula, int pivot, const Clause &rare,
                             unsigned depth, const std::function<void(Proof)> &consider) const
    {
        consider(branching(formula, pivot, &rare, depth));  // all visible D literals
        if (!try_tail_subsets) return;

        std::vector<int> tail;
        for (int lit : rare.literals) if (lit != -pivot) tail.push_back(lit);
        if (tail.size() >= MAX_GROUP_VARIABLES) return;
        const unsigned full = (1u << tail.size()) - 1;
        for (unsigned subset = 1; subset < full; ++subset)
        {
            // Cover x=1, and x=0 with the chosen literals false. Omitted
            // rows keep the rare clause true when flipped to the first group.
            Proof result = node("cover", formula);
            result.variables.push_back(std::abs(pivot));
            int right = pivot < 0 ? 1 : 0;
            for (std::size_t i = 0; i < tail.size(); ++i)
                if (subset & (1u << i))
                {
                    if (tail[i] < 0) right |= 1 << result.variables.size();
                    result.variables.push_back(std::abs(tail[i]));
                }
            std::vector<int> left_rows;
            for (int row = pivot > 0 ? 1 : 0; row < (1 << result.variables.size()); row += 2)
                left_rows.push_back(row);
            result.alternatives.push_back(descend(materialize_group_residual(formula, result.variables, left_rows), depth, left_rows));
            result.alternatives.push_back(descend(materialize_group_residual(formula, result.variables, {right}), depth, {right}));
            consider(std::move(result));
        }
    }

    std::optional<Proof> accelerate(const Formula &formula, unsigned depth) const
    {
        if (!folds) return std::nullopt;
        // q > 1, so comparing m is equivalent to comparing q^m.
        auto measure = [](const Formula &f) { return Rational(f.clauses.size()); };
        for (auto &fold : fold_candidates(formula))
        {
            auto step = apply_fold(formula, fold);
            if (!admissible(formula, step, measure)) continue;
            auto proof = reduction("fold", formula, 0, std::move(step), depth);
            proof.fold = std::make_shared<Fold>(std::move(fold));
            return proof;
        }
        for (auto guard : guard_candidates(formula))
        {
            auto step = guard_delete(formula, guard);
            if (!admissible(formula, step, measure)) continue;
            auto proof = reduction("guard_delete", formula, 0, std::move(step), depth);
            proof.guard = guard;
            return proof;
        }
        return std::nullopt;
    }

    Proof continue_on(const Formula &formula, unsigned depth, bool root = false) const
    {
        if (auto reduced = reduce_first(formula))
            return reduction(reduced->rule, formula, reduced->pivot, std::move(reduced->step), depth);

        if (auto fast = accelerate(formula, depth)) return std::move(*fast);
        Proof best = node("call", formula);
        if (!depth) return best;
        const auto m = formula.clauses.size();
        auto best_cost = costs.price(best, m);
        auto consider = [&](Proof candidate) {
            // `call` is a valid stop after progress, but cannot compete with
            // real branches when choosing the root strategy of a manual case.
            auto cost = costs.price(candidate, m);
            if ((root && best.kind == "call") || cost < best_cost)
            {
                best = std::move(candidate);
                best_cost = std::move(cost);
            }
        };
        for (const auto &[id, occ] : occurrences(formula))
        {
            consider(branching(formula, id, nullptr, depth - 1));
            if (occ.negative.size() == 1 && occ.negative[0]->literals.size() > 1)
                minority_candidates(formula, id, *occ.negative[0], depth - 1, consider);
            if (occ.positive.size() == 1 && occ.positive[0]->literals.size() > 1)
                minority_candidates(formula, -id, *occ.positive[0], depth - 1, consider);
        }
        return best;
    }

public:
    explicit Search(const CostTable &costs, bool try_tail_subsets = false, bool grouped = true,
                    bool folds = false)
        : costs(costs), try_tail_subsets(try_tail_subsets), grouped(grouped), folds(folds) {}

    Proof run(const Formula &formula, Proof best, unsigned depth) const
    {
        std::vector<int> ids;
        for (const auto &entry : occurrences(formula)) ids.push_back(entry.first);
        if (ids.empty() || ids.size() > MAX_GROUP_VARIABLES) return best;
        auto retained = undominated_rows(formula, ids);
        std::vector<WeightedGroup> candidates;
        std::vector<Alternative> alternatives;
        auto consider_group = [&](const std::vector<int> &rows) {
            if (rows.size() == (1u << ids.size())) return; // the identity substitution
            std::vector<int> coverage;
            for (std::size_t i = 0; i < retained.size(); ++i)
                if (std::binary_search(rows.begin(), rows.end(), retained[i])) coverage.push_back(i);
            if (coverage.empty()) return;
            auto alt = descend(materialize_group_residual(formula, ids, rows), depth, rows);
            if (!alt.decrease)
            {
                const auto drops = branching_vector(*alt.proof);
                if (std::find(drops.begin(), drops.end(), 0) != drops.end()) return;
            }
            candidates.push_back({std::move(coverage), costs.price(*alt.proof, formula.clauses.size())});
            alternatives.push_back(std::move(alt));
        };
        if (grouped) enumerate_substitution_groups(ids.size(), consider_group);
        else for (int row : retained) consider_group({row});
        if (auto cover = minimum_group_cover(static_cast<int>(retained.size()), candidates);
            cover && cover->weight < costs.price(best, formula.clauses.size()))
        {
            best = node("cover", formula);
            best.variables = std::move(ids);
            for (int group : cover->groups) best.alternatives.push_back(alternatives.at(group));
        }
        return best;
    }

    Proof run(const TemplateCase &item, unsigned depth) const
    {
        const auto &formula = item.formula;
        if (auto fast = accelerate(formula, depth))
        {
            // A guard alone proves rank progress, but the dispatcher also
            // requires progress in m at every induction call.
            if (costs.accepts(branching_vector(*fast))) return std::move(*fast);
        }
        return run(formula, branching(formula, 1, item.balanced ? nullptr : &formula.clauses.at(2), depth), depth);
    }

    Proof run(const Formula &formula, unsigned depth) const
    {
        auto normalized = normalize(formula);
        if (normalized.decrease ||
            !std::equal(normalized.residual.clauses.begin(), normalized.residual.clauses.end(),
                        formula.clauses.begin(), [](const Clause &a, const Clause &b) { return a.literals == b.literals; }))
        {
            Proof result = node("normalize", formula);
            auto child = run(normalized.residual, depth);
            result.alternatives.push_back({std::move(normalized.offset), normalized.decrease, {},
                            std::make_shared<Proof>(std::move(child))});
            return result;
        }
        return run(formula, continue_on(formula, depth + 1, true), depth);
    }
};
} // namespace

Proof search(const TemplateCase &item, const CostTable &costs, unsigned depth, bool folds)
{
    return Search(costs, false, true, folds).run(item, depth);
}
Proof search(const Formula &formula, const CostTable &costs, unsigned depth, bool grouped)
{
    return Search(costs, grouped, grouped).run(formula, depth);
}

std::optional<TailSplit> empty_divide(const Formula &formula, const CostTable &costs,
                                      unsigned depth)
{
    std::optional<TailSplit> best;
    Cost best_cost;
    for (std::size_t i = 0; i < formula.clauses.size(); ++i)
        if (auto children = split_tail(formula, i))
        {
            auto empty_cost = costs.price(search(children->first, costs, depth), formula.clauses.size());
            auto nonempty_cost = costs.price(search(children->second, costs, depth), formula.clauses.size());
            auto worst = std::max(empty_cost, nonempty_cost);
            if (!best || worst < best_cost)
            {
                best_cost = std::move(worst);
                best = std::move(children);
            }
        }
    return best;
}
} // namespace weighted
