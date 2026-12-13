#pragma once

#include "cnf.h"
#include <boost/rational.hpp>
#include <cstdint>

namespace weighted {
struct Proof;
using Rational = boost::rational<cpp_int>;
using Exponents = std::vector<std::int64_t>;
using Vector = std::vector<std::size_t>;
struct Monomial {
    Rational coefficient;
    Exponents powers;
};
using Mass = std::vector<Monomial>; // sum over calls
using Potential = std::function<Exponents(const Formula &)>;

Rational power(Rational base, std::int64_t exponent);
Monomial operator*(const Monomial &a, const Monomial &b);
Rational evaluate(const Mass &mass, const std::vector<Rational> &bases);
Mass from_vector(const Vector &drops);
Mass mass(const Proof &proof, const Potential &potential);
Exponents clauses(const Formula &formula);
Vector branching_vector(const Proof &proof);

struct FeatureBounds {
    std::size_t lower;
    std::optional<std::size_t> upper; // unknown outside an open neighbourhood
};
FeatureBounds maximum_degree(const Formula &formula, bool complete);
} // namespace weighted
