#pragma once
#include <iosfwd>
#include <set>
#include <vector>

namespace minones {
using Clause = std::vector<int>;
using Formula = std::set<Clause>;
struct Action {
    Clause pins;
    Formula added;
};

struct State {
    Formula formula;
    int budget;
    Formula marks;
    State(Formula input, int k, Formula marked = {});
    bool reject() const;
    Formula working() const;
    int height() const;
    State apply(const Action &action) const;
};
int synthesize(std::istream &in, std::ostream &out);
}
