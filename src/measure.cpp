#include "measure.h"
#include "residual_search.h"

#include <limits>
#include <stdexcept>

namespace weighted {
namespace {
std::int64_t checked(std::size_t n)
{
    if (n > INT64_MAX) throw std::overflow_error("feature overflow");
    return static_cast<std::int64_t>(n);
}

std::int64_t narrow(const cpp_int &n)
{
    if (n < INT64_MIN || n > INT64_MAX) throw std::overflow_error("exponent overflow");
    return n.convert_to<std::int64_t>();
}
}

Rational power(Rational base, std::int64_t exponent)
{
    auto n = static_cast<std::uint64_t>(exponent);
    if (exponent < 0)
    {
        if (!base.numerator()) throw std::domain_error("negative power of zero");
        base = Rational(1) / base;
        n = 0 - n;
    }
    Rational result(1);
    while (n)
    {
        if (n & 1) result *= base;
        n >>= 1;
        if (n) base *= base;
    }
    return result;
}

Monomial operator*(const Monomial &a, const Monomial &b)
{
    if (a.powers.size() != b.powers.size()) throw std::invalid_argument("power dimension");
    Monomial result{a.coefficient * b.coefficient, a.powers};
    for (std::size_t i = 0; i < result.powers.size(); ++i)
        result.powers[i] = narrow(cpp_int(a.powers[i]) + b.powers[i]);
    return result;
}

Rational evaluate(const Mass &mass, const std::vector<Rational> &bases)
{
    Rational sum(0);
    for (const auto &term : mass)
    {
        if (bases.size() != term.powers.size()) throw std::invalid_argument("base dimension");
        auto value = term.coefficient;
        for (std::size_t i = 0; i < bases.size(); ++i)
            value *= power(bases[i], term.powers[i]);
        sum += value;
    }
    return sum;
}

Mass from_vector(const Vector &drops)
{
    Mass result;
    for (auto d : drops) result.push_back({1, {-checked(d)}});
    return result;
}

Exponents clauses(const Formula &formula) { return {checked(formula.clauses.size())}; }

Mass mass(const Proof &proof, const Potential &potential)
{
    auto parent = potential(proof.formula);
    if (proof.kind == "call") return {{1, Exponents(parent.size())}};
    Mass result;
    for (const auto &alt : proof.alternatives)
    {
        auto delta = potential(alt.proof->formula);
        if (delta.size() != parent.size()) throw std::invalid_argument("feature dimension");
        for (std::size_t i = 0; i < delta.size(); ++i)
            delta[i] = narrow(cpp_int(delta[i]) - parent[i]);
        for (const auto &term : mass(*alt.proof, potential))
            result.push_back(Monomial{1, delta} * term);
    }
    return result;
}

Vector branching_vector(const Proof &proof)
{
    if (proof.kind == "call") return {0};
    Vector result;
    for (const auto &alt : proof.alternatives)
        for (auto d : branching_vector(*alt.proof)) result.push_back(d + alt.decrease);
    return result;
}

FeatureBounds maximum_degree(const Formula &formula, bool complete)
{
    std::size_t lower = 0;
    for (const auto &[id, occ] : occurrences(formula))
        lower = std::max(lower, occ.positive.size() + occ.negative.size());
    for (const auto &c : formula.clauses)
        for (const auto &tail : c.tails)
        {
            complete = false;
            if (tail.nonempty && !lower) lower = 1;
        }
    return {lower, complete ? std::optional<std::size_t>(lower) : std::nullopt};
}
} // namespace weighted
