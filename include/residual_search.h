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

// Search the declared template; the explicit baseline remains a candidate.
Proof search(const TemplateCase &item, const CostTable &costs, unsigned depth, bool folds = false);
Proof search(const Formula &formula, const CostTable &costs, unsigned depth, bool grouped = true);
// Among possible shape splits, retain the one with least worst child cost.
std::optional<TailSplit> empty_divide(const Formula &formula, const CostTable &costs,
                                      unsigned depth);
} // namespace weighted
