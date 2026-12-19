#pragma once

#include "cnf.h"
#include <ostream>

namespace weighted { struct Proof; }

namespace weighted::json {
template<class T>
void integers(std::ostream &out, const std::vector<T> &values)
{
    out << '[';
    for (std::size_t i = 0; i < values.size(); ++i)
    {
        if (i) out << ',';
        out << values[i];
    }
    out << ']';
}

void strategy(std::ostream &out, const Proof &node);
void expression(std::ostream &out, const Weight &weight);
void formula(std::ostream &out, const Formula &value);
void choice(std::ostream &out, const TailChoice &choice);
}
