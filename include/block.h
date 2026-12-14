#pragma once

#include "measure.h"
#include <array>
#include <string>

namespace weighted {
// As in Formula, every explicit variable is closed: opaque tails may
// overlap each other but contain no occurrence of an explicit variable.
struct BlockRow {
    std::array<int, 2> signs;
    Clause remainder; // original ID and weight, with both heads stripped
};
struct Block {
    int x, y;
    std::string key;
    std::vector<BlockRow> rows; // canonical order, original signs
};
Block extract_block(const Formula &formula, int x, int y);

struct OutputGroup {
    std::vector<int> head;
    std::vector<Id> ids;
};
struct Fold {
    Block block;
    std::vector<OutputGroup> groups;
};
std::vector<Fold> fold_candidates(const Formula &formula);
Transition apply_fold(const Formula &formula, const Fold &fold);
struct Guard {
    int x, y; // signed guard literal and positive guarded variable
    Id clause;
};
std::vector<Guard> guard_candidates(const Formula &formula);
Transition guard_delete(const Formula &formula, Guard guard);

// Optional accelerations leave the input untouched when the test fails.
using Measure = std::function<Rational(const Formula &)>;
bool admissible(const Formula &before, const Transition &step, const Measure &measure);

using Assignment = std::map<int, bool>;
void restore_fold(const Block &block, Assignment &values,
                  const std::map<Id, cpp_int> &weights = {},
                  const std::map<Id, bool> &tails = {});
} // namespace weighted
