#pragma once

#include "block.h"

#include <memory>
#include <string>

namespace weighted {
struct Target {
    bool sqrt2 = true;
    cpp_int numerator = 0, denominator = 0;
    bool use_measure = false;
};
Target parse_target(const std::string &text);
// The two coefficients have a common positive denominator, fixed by the
// cost table for this search. Comparison never rounds sqrt(2).
struct Cost {
    cpp_int a = 0, b = 0;
    friend bool operator<(const Cost &left, const Cost &right);
    friend Cost operator+(const Cost &left, const Cost &right);
};

class CostTable {
public:
    CostTable(const Target &target, std::size_t m);
    Cost weight(const Vector &vector, std::size_t accumulated = 0) const;
    bool accepts(const Vector &vector) const;
    // Sum cached path terms directly at calls, relative to the same parent.
    Cost price(const Proof &proof, std::size_t parent_m) const;
private:
    std::vector<Cost> terms;
};

struct Alternative {
    Weight offset;
    std::size_t decrease;
    std::vector<int> rows; // only for a cover
    std::shared_ptr<const Proof> proof;
};
struct Proof {
    std::string kind;
    Formula formula;
    int pivot = 0;
    std::vector<int> variables; // only for a cover
    std::vector<Alternative> alternatives;
    std::shared_ptr<const Fold> fold;
    std::optional<Guard> guard;
};
std::size_t proof_size(const Proof &proof);

// Search the declared template; the explicit baseline remains a candidate.
Proof search(const TemplateCase &item, const CostTable &costs, unsigned depth, bool folds = false);
Proof search_seeded(const Formula &formula, const CostTable &costs, unsigned depth,
                    bool folds, int pivot, const Clause *rare);
Proof search(const Formula &formula, const CostTable &costs, unsigned depth, bool grouped = true);

// Independent permissions for the synthesis language. Depth counts additional
// branch levels below the first action, as in the interactive command.
struct LocalActions {
    bool assign_both = true;
    bool minority = true;
    bool group_cover = true;
    bool fold = false;
};
std::optional<Proof> search_local(const Formula &formula, const CostTable &costs,
                                  unsigned depth, LocalActions actions);

// Each strategy includes its input snapshot. Both prices use the caller's
// exact CostTable unit, costs.weight({0}). Clause IDs survive permutations.
struct TailEvaluation {
    Id clause;
    Proof empty, nonempty;
    Cost empty_cost, nonempty_cost;
};
std::vector<TailEvaluation> empty_divisions(const Formula &formula, const CostTable &costs,
                                             unsigned depth);
// A closed variable cannot occur in an opaque tail. Its occurrences in
// other clauses are accounted for when it is first exposed.
void neighbour_divisions(const Formula &formula, const std::vector<ExposureDegree> &degrees,
                         const std::function<void(Id, const TailChoice &, Formula)> &visit);
// Among possible shape splits, retain the one with least worst child cost.
std::optional<TailSplit> empty_divide(const Formula &formula, const CostTable &costs,
                                      unsigned depth);
} // namespace weighted
