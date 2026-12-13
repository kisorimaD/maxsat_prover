#include "cnf.h"

#include <algorithm>
#include <cstdlib>
#include <set>
#include <stdexcept>

namespace weighted {
Weight Weight::number(cpp_int value)
{
    if (value < 0) throw std::invalid_argument("negative clause weights are unsupported");
    Weight result;
    result.value = std::move(value);
    return result;
}

Weight Weight::input(Id parameter)
{
    Weight result;
    result.kind = symbol;
    result.parameter = parameter;
    return result;
}

cpp_int Weight::evaluate(const std::map<Id, cpp_int> &inputs) const
{
    if (kind == constant) return value;
    if (kind == symbol)
    {
        const auto &weight = inputs.at(parameter);
        if (weight <= 0) throw std::invalid_argument("input weights must be positive");
        return weight;
    }
    if (kind == sum)
    {
        cpp_int result = 0;
        for (const auto &term : args) result += term.evaluate(inputs);
        return result;
    }
    auto a = args.at(0).evaluate(inputs), b = args.at(1).evaluate(inputs);
    return kind == minimum ? std::min(a, b) : std::max(a, b);
}

Weight add(std::vector<Weight> terms)
{
    terms.erase(std::remove_if(terms.begin(), terms.end(), [](const Weight &term) {
        return term.kind == Weight::constant && term.value == 0;
    }), terms.end());
    if (terms.size() == 1) return std::move(terms.front());
    if (std::all_of(terms.begin(), terms.end(), [](const Weight &term) {
        return term.kind == Weight::constant;
    }))
    {
        cpp_int value = 0;
        for (const auto &term : terms) value += term.value;
        return Weight::number(std::move(value));
    }
    Weight result;
    result.kind = Weight::sum;
    result.args = std::move(terms);
    return result;
}

Weight extremum(Weight::Kind kind, const Weight &a, const Weight &b)
{
    if (a.kind == Weight::constant && b.kind == Weight::constant)
        return Weight::number(kind == Weight::minimum ? std::min(a.value, b.value)
                                                      : std::max(a.value, b.value));
    Weight result;
    result.kind = kind;
    result.args = {a, b};
    return result;
}

std::map<int, Occurrences> occurrences(const Formula &formula)
{
    std::map<int, Occurrences> result;
    for (const auto &clause : formula.clauses)
        for (int lit : clause.literals)
        {
            auto &occ = result[std::abs(lit)];
            (lit > 0 ? occ.positive : occ.negative).push_back(&clause);
        }
    return result;
}

namespace {
// An image {0, b} denotes a constant; otherwise its sign is significant.
using Image = std::pair<int, bool>;

Transition substitute(const Formula &formula, const std::map<int, Image> &image)
{
    Transition result{{{}, formula.next_id}, {}, 0};
    std::vector<Weight> terms;
    for (const auto &clause : formula.clauses)
    {
        if (clause.weight.kind == Weight::constant && clause.weight.value == 0) continue;
        std::set<int> literals;
        bool satisfied = false;
        for (int lit : clause.literals)
        {
            auto it = image.find(std::abs(lit));
            if (it != image.end())
            {
                auto [representative, flip_or_value] = it->second;
                if (!representative)
                {
                    if (flip_or_value == (lit > 0))
                    {
                        satisfied = true;
                        break;
                    }
                    continue;
                }
                lit = flip_or_value != (lit < 0) ? -representative : representative;
            }
            if (literals.count(-lit))
            {
                satisfied = true;
                break;
            }
            literals.insert(lit);
        }
        if (satisfied)
            terms.push_back(clause.weight);
        else if (!literals.empty() || !clause.tails.empty())
            result.residual.clauses.push_back({clause.id, {literals.begin(), literals.end()},
                                               clause.tails, clause.weight});
    }
    result.offset = add(std::move(terms));
    result.decrease = formula.clauses.size() - result.residual.clauses.size();
    return result;
}

void add_input(Formula &formula, std::vector<int> literals)
{
    Id id = formula.next_id++;
    std::sort(literals.begin(), literals.end());
    formula.clauses.push_back({id, std::move(literals), {{id, false}}, Weight::input(id)});
}
} // namespace

Transition normalize(const Formula &formula) { return substitute(formula, {}); }

Transition assign(const Formula &formula, const std::vector<int> &truths)
{
    std::map<int, Image> image;
    for (int lit : truths)
    {
        if (!lit) throw std::invalid_argument("zero assignment literal");
        auto [it, inserted] = image.emplace(std::abs(lit), Image{0, lit > 0});
        if (!inserted && it->second.second != (lit > 0))
            throw std::invalid_argument("contradictory assignment");
    }
    return substitute(formula, image);
}

Transition materialize_group_residual(const Formula &formula, const std::vector<int> &ids,
                                      const std::vector<int> &rows)
{
    if (ids.empty() || ids.size() > MAX_GROUP_VARIABLES || rows.empty() || rows.size() > (1u << ids.size()) ||
        std::set<int>(ids.begin(), ids.end()).size() != ids.size() ||
        std::any_of(ids.begin(), ids.end(), [](int id) { return id <= 0; }) ||
        std::set<int>(rows.begin(), rows.end()).size() != rows.size() ||
        std::any_of(rows.begin(), rows.end(), [&](int row) { return row < 0 || row >= (1 << ids.size()); }))
        throw std::invalid_argument("invalid substitution group dimensions");

    unsigned int full = (1u << rows.size()) - 1;
    std::map<unsigned int, int> representatives;
    std::map<int, Image> image;
    for (std::size_t i = 0; i < ids.size(); ++i)
    {
        unsigned int column = 0;
        for (std::size_t j = 0; j < rows.size(); ++j)
            if ((rows[j] >> i) & 1) column |= 1u << j;
        if (column == 0 || column == full)
            image[ids[i]] = {0, column == full};
        else if (auto same = representatives.find(column); same != representatives.end())
            image[ids[i]] = {same->second, false};
        else if (auto inverse = representatives.find(full ^ column); inverse != representatives.end())
            image[ids[i]] = {inverse->second, true};
        else
        {
            representatives.emplace(column, ids[i]);
            image[ids[i]] = {ids[i], false};
        }
    }
    // Distinct rows have distinct projections on the representatives; the
    // cardinality check therefore implies the full Boolean product.
    if (rows.size() != (1u << representatives.size()))
        throw std::invalid_argument("substitution representatives are not independent");
    return substitute(formula, image);
}

std::vector<int> undominated_rows(const Formula &formula, const std::vector<int> &ids)
{
    if (ids.empty() || ids.size() > MAX_GROUP_VARIABLES) throw std::invalid_argument("invalid cover size");
    std::map<int, std::size_t> positions;
    for (std::size_t i = 0; i < ids.size(); ++i) positions.emplace(ids[i], i);
    std::vector<std::set<Id>> satisfied(1u << ids.size());
    for (std::size_t row = 0; row < satisfied.size(); ++row)
        for (const auto &clause : formula.clauses)
            for (int lit : clause.literals)
            {
                auto it = positions.find(std::abs(lit));
                if (it != positions.end() && bool((row >> it->second) & 1) == (lit > 0))
                {
                    satisfied[row].insert(clause.id);
                    break;
                }
            }
    std::vector<int> result;
    for (std::size_t row = 0; row < satisfied.size(); ++row)
    {
        bool dominated = false;
        for (std::size_t other = 0; other < satisfied.size(); ++other)
            if ((satisfied[other].size() > satisfied[row].size() ||
                 (satisfied[other].size() == satisfied[row].size() && other < row)) &&
                std::includes(satisfied[other].begin(), satisfied[other].end(),
                              satisfied[row].begin(), satisfied[row].end()))
            {
                dominated = true;
                break;
            }
        if (!dominated) result.push_back(static_cast<int>(row));
    }
    return result;
}

Formula root_formula(unsigned positive, unsigned negative, bool minority_unit)
{
    if (!positive || !negative || positive > 30 || negative > 30 ||
        positive + negative > 30 || (minority_unit && negative != 1))
        throw std::invalid_argument("expected positive degrees summing to at most 30; unit requires negative degree 1");
    Formula formula;
    for (unsigned i = 0; i < positive; ++i) add_input(formula, {1});
    for (unsigned i = 0; i < negative; ++i) add_input(formula, {-1});
    if (minority_unit) formula.clauses.back().tails.clear();
    return formula;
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
std::optional<TailSplit> split_tail(const Formula &formula, std::size_t clause_index)
{
    const auto &tails = formula.clauses.at(clause_index).tails;
    if (tails.size() != 1 || tails.front().nonempty) return std::nullopt;
    auto id = tails.front().id;
    TailSplit children{formula, formula};
    // Update every reference to this tail, if the atom is shared.
    for (auto &clause : children.first.clauses)
        clause.tails.erase(std::remove_if(clause.tails.begin(), clause.tails.end(),
            [id](const Tail &tail) { return tail.id == id; }), clause.tails.end());
    for (auto &clause : children.second.clauses)
        for (auto &tail : clause.tails)
            if (tail.id == id) tail.nonempty = true;
    return children;
}

void refine_tail(const Formula &formula, std::size_t clause_index, int variable,
                 const std::vector<ExposureDegree> &degrees,
                 const std::function<void(const TailChoice &, Formula)> &visit)
{
    if (degrees.empty() || std::any_of(degrees.begin(), degrees.end(), [](const auto &degree) {
            return degree.positive < 1 || degree.negative < 1 ||
                   (degree.singleton && degree.negative != 1);
        }))
        throw std::invalid_argument("invalid exposure degrees; singleton requires negative degree 1");
    const auto stats = occurrences(formula);
    if (variable <= 0 || stats.count(variable))
        throw std::invalid_argument("exposure needs a fresh variable");
    const auto &selected = formula.clauses.at(clause_index);
    if (selected.tails.size() != 1)
        throw std::invalid_argument("exposure needs one clause-local tail");

    std::set<Id> tail_ids;
    std::vector<std::size_t> candidates;
    for (std::size_t i = 0; i < formula.clauses.size(); ++i)
    {
        const auto &tails = formula.clauses[i].tails;
        if (tails.empty()) continue;
        if (tails.size() != 1 || !tail_ids.insert(tails.front().id).second)
            throw std::invalid_argument("exposure requires one unshared tail per clause");
        if (i != clause_index) candidates.push_back(i);
    }
    if (!selected.tails.front().nonempty)
    {
        auto empty = formula;
        empty.clauses[clause_index].tails.clear();
        visit({}, std::move(empty));
    }

    // The chosen literal is +variable. Fill unused occurrences by adding
    // distinct new input clauses, each with its own weight and opaque tail.
    auto add_literal = [](Clause &clause, int literal) {
        auto &literals = clause.literals;
        literals.insert(std::lower_bound(literals.begin(), literals.end(), literal), literal);
    };
    Formula exposed = formula;
    add_literal(exposed.clauses[clause_index], variable);
    // The known nonemptiness is witnessed by the exposed literal; the
    // remainder of that tail may be empty, here and in other placements.
    exposed.clauses[clause_index].tails.front().nonempty = false;
    for (const auto &degree : degrees)
    {
        TailChoice choice{degree.positive, degree.negative, std::vector<int>(formula.clauses.size(), 0)};
        choice.placements[clause_index] = 1;
        auto enumerate = [&](auto &&self, std::size_t k, int pos, int neg) -> void {
            if (k == candidates.size())
            {
                auto child = exposed;
                for (int i = 0; i < pos; ++i) add_input(child, {variable});
                for (int i = 0; i < neg; ++i)
                {
                    add_input(child, {-variable});
                    if (degree.singleton) child.clauses.back().tails.clear();
                }
                visit(choice, std::move(child));
                return;
            }
            self(self, k + 1, pos, neg);
            auto &clause = exposed.clauses[candidates[k]];
            int &role = choice.placements[candidates[k]];
            const bool was_nonempty = clause.tails.front().nonempty;
            clause.tails.front().nonempty = false;
            if (pos)
            {
                role = 1;
                add_literal(clause, variable);
                self(self, k + 1, pos - 1, neg);
                clause.literals.erase(std::lower_bound(clause.literals.begin(), clause.literals.end(), variable));
            }
            if (neg && !degree.singleton)
            {
                role = -1;
                add_literal(clause, -variable);
                self(self, k + 1, pos, neg - 1);
                clause.literals.erase(std::lower_bound(clause.literals.begin(), clause.literals.end(), -variable));
            }
            role = 0;
            clause.tails.front().nonempty = was_nonempty;
        };
        enumerate(enumerate, 0, degree.positive - 1, degree.negative);
    }
}

void refine_balanced_tail(const Formula &formula, std::size_t clause_index, int variable,
                          const std::function<void(const TailChoice &, Formula)> &visit)
{
    refine_tail(formula, clause_index, variable, {{1, 2}, {2, 1}, {2, 2}}, visit);
}
} // namespace weighted
