#pragma once

#include <boost/multiprecision/cpp_int.hpp>
#include <cstddef>
#include <functional>
#include <limits>
#include <map>
#include <optional>
#include <utility>
#include <vector>

namespace weighted {
using boost::multiprecision::cpp_int;
using Id = std::size_t;
inline constexpr int MAX_GROUP_VARIABLES = 4;

// The only free parameters are positive integer input weights. In a concrete
// instance the leaves can instead be arbitrary-precision integer constants.
struct Weight {
    enum Kind { constant, symbol, sum, minimum, maximum } kind = constant;
    cpp_int value = 0;
    Id parameter = 0;
    std::vector<Weight> args;

    static Weight number(cpp_int value);
    static Weight input(Id parameter);
    cpp_int evaluate(const std::map<Id, cpp_int> &inputs) const;
};
Weight add(std::vector<Weight> terms);
Weight extremum(Weight::Kind kind, const Weight &a, const Weight &b);

struct Tail {
    Id id;
    bool nonempty = false;
};

struct Clause {
    Id id;
    std::vector<int> literals;
    std::vector<Tail> tails;
    Weight weight;
};

struct Formula {
    std::vector<Clause> clauses;
    // High-water mark, inherited across transitions, including substitutions.
    Id next_id = 1;
};

struct Transition {
    Formula residual;
    Weight offset;
    std::size_t decrease;
};

struct Occurrences {
    std::vector<const Clause *> positive, negative;
};
std::map<int, Occurrences> occurrences(const Formula &formula);
Transition normalize(const Formula &formula);
// Each signed literal in `truths` is set true. Tail-only clauses are retained.
Transition assign(const Formula &formula, const std::vector<int> &truths);
Transition resolve11(const Formula &formula, int pivot, const Clause &a, const Clause &b);
struct Reduction {
    const char *rule;
    int pivot;
    Transition step;
};
std::optional<Reduction> reduce_first(const Formula &formula);
void add_input(Formula &formula, std::vector<int> literals);
Formula root_formula(unsigned positive, unsigned negative, bool minority_unit);
Transition materialize_group_residual(const Formula &formula, const std::vector<int> &ids,
                                      const std::vector<int> &rows);
std::vector<int> undominated_rows(const Formula &formula, const std::vector<int> &ids);

struct TemplateCase {
    bool balanced;
    int neighbor_positive = 0;
    std::vector<int> placements;
    Formula formula;
};
std::vector<TemplateCase> baseline_cases();
struct TailChoice {
    int positive = 0, negative = 0; // zero denotes the empty-tail case
    std::vector<int> placements;    // occurrence signs aligned with parent clauses
};
// Classify a tail by its shape, without assigning any underlying literal.
using TailSplit = std::pair<Formula, Formula>;
std::optional<TailSplit> split_tail(const Formula &formula, std::size_t clause_index);
struct ExposureDegree {
    int positive, negative;
    bool singleton = false;  // the sole negative occurrence is a unit clause
};
// Visit the empty-tail case (if possible) and all signed placements. A
// bounded prefix is useful for interrupted searches, never as a partition.
void refine_tail(const Formula &formula, std::size_t clause_index, int variable,
                 const std::vector<ExposureDegree> &degrees,
                 const std::function<void(const TailChoice &, Formula)> &visit,
                 std::size_t limit = std::numeric_limits<std::size_t>::max());
// Certified (2,2) dispatcher: the higher-degree cases have been excluded.
void refine_balanced_tail(const Formula &formula, std::size_t clause_index, int variable,
                          const std::function<void(const TailChoice &, Formula)> &visit);
} // namespace weighted
