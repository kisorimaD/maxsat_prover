#pragma once

#include "residual_search.h"

#include <iosfwd>

namespace weighted {
struct BalancedCoverage {
    TailChoice choice;
    Id inspected_clause = 0;  // 0 for a strategy leaf
    std::vector<BalancedCoverage> children;
    Proof proof;
};

// Search the (2,2) neighbourhood, refining only a failed strategy leaf.
struct BalancedAudit {
    BalancedCoverage coverage;
    unsigned unresolved;
};
BalancedAudit audit_balanced(const Target &target, unsigned inspections, unsigned depth,
                             std::ostream &report, bool folds = false);
}
