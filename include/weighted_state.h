#pragma once
#include "measure.h"
#include <iosfwd>

namespace weighted::priority {
struct Step {
    std::string rule;
    cpp_int penalty;
    std::vector<int> truths;
    std::vector<Clause> removed;
    std::map<int, Id> matching;
};
struct State {
    Formula formula;
    cpp_int penalty = 0;
    std::vector<Step> trace;
    std::map<int, Id> injection;
};
Exponents features(const Formula &formula);
State clean(Formula formula, const std::vector<int> &first = {});
int clean_stream(std::istream &input, std::ostream &out);
int effects(std::ostream &out);
}
