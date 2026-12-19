#pragma once

#include "residual_search.h"

#include <functional>
#include <vector>

// Images of substitutions by constants and signed representative variables.
// Each representable group is visited once, in a deterministic order.
void enumerate_substitution_groups(
    int variable_count,
    const std::function<void(const std::vector<int>&)> &visit);

struct WeightedGroup {
    std::vector<int> coverage; // indices in the undominated assignment universe
    weighted::Cost weight;    // branching cost, not a clause weight
    std::size_t nodes = 0;    // optional additive tie-break for synthesized proofs
};

struct GroupCover {
    weighted::Cost weight;
    std::vector<int> groups; // indices in the input candidate list
};

// Exact weighted set cover. Groups may overlap.
std::optional<GroupCover> minimum_group_cover(int assignment_count,
                                              const std::vector<WeightedGroup> &candidates);

// One candidate is one action across all scenarios. Use distinct row IDs
// for (scenario, assignment) pairs when coverage depends on the scenario.
struct ScenarioGroup {
    std::vector<int> coverage;
    std::vector<weighted::Rational> costs;
};
struct ScenarioCover {
    std::vector<weighted::Rational> costs;
    std::vector<int> groups;
};
std::vector<ScenarioCover> pareto_group_covers(int rows, std::size_t scenarios,
                                               const std::vector<ScenarioGroup> &actions);
