# Adapted from the signed research implementation in weighted_maxsat_np.
"""Generate signed local covers for a common minority clause after a payment.

Each selected variable has a private sign convention. In the majority it has
two occurrences of positive weight and one occurrence in a common penalty D.
Its sole minority occurrence is in a common clause of positive weight. No
hidden tail contains a selected variable. We allow partial assignments whose
free coordinates can adapt to the optimum for each tail separately.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product

Q = Fraction(14422, 10000)


def patterns(k):
    for size in range(2, 2 * k + 1):
        for heads in combinations_with_replacement(range(1, 2**k), size):
            if all(sum(bool(m & (1 << i)) for m in heads) == 2 for i in range(k)):
                yield heads


def actions(k, heads):
    all_rows = range(1 << k)

    def score(bits):
        pos = sum(1 << i for i, h in enumerate(heads) if bits & h)
        return pos | (int(bits + 1 < 1 << k) << len(heads))

    best = {}
    for pins in product("01*", repeat=k):
        one = sum(1 << i for i, b in enumerate(pins) if b == "1")
        zero = sum(1 << i for i, b in enumerate(pins) if b == "0")
        fixed = [score(t) for t in all_rows if (t & one) == one and not t & zero]
        mask = sum(1 << r for r in all_rows if any(score(r) & v == score(r) for v in fixed))
        drop = 1 + sum(bool(h & one) for h in heads) + bool(zero)
        candidate = (Q ** (-drop), -pins.count("*"), "".join(pins), drop)
        if mask not in best or candidate < best[mask]:
            best[mask] = candidate
    return [(mask, w, name, d) for mask, (w, _, name, d) in sorted(best.items())]


def optimize(k, heads):
    options = actions(k, heads)

    @lru_cache(maxsize=None)
    def cover(todo):
        if not todo:
            return Fraction(), ()

        def choices():
            for rows, w, action, d in options:
                if not rows & (todo & -todo):
                    continue
                rest, steps = cover(todo & ~rows)
                yield w + rest, ((action, d),) + steps

        return min(choices())

    price, steps = cover((1 << (1 << k)) - 1)
    # Force D to be false in one separate branch. This removes D and
    # satisfies the common minority. No other removal is needed here.
    return price + Q**-2, steps


def certificate():
    rules = []
    for k in (1, 2, 3):
        for heads in patterns(k):
            price, steps = optimize(k, heads)
            decision = "cover" if price <= 1 else "defer"
            if k == 3 and decision == "defer":
                raise ArithmeticError("the graph terminal supports at most two pivots")
            rules.append(dict(pivots=k, heads=heads, decision=decision, paid=steps))
    return dict(version=1, q=str(Q), common=rules)


def refine(row):
    """Expose the empty tails of majority slots. Empty residual clauses disappear too."""
    heads = row["heads"]
    results = []
    for empty in range(1 << len(heads)):
        # After refusing D all these positive heads are false and empty.
        # The same paid cover remains valid whatever the tails are.
        drops = [2 + empty.bit_count()] + [d for pins, d in row["paid"]]
        price = sum(Q**-d for d in drops)
        results.append("cover" if price <= 1 else "graph")
    return dict(heads=heads, refinements=results)


def bound(tau):
    # q^j-j increases, q^(-tau) decreases on q>1.
    def feasible(q):
        return all(q**j > j and (q**j - j) ** tau.denominator * q**tau.numerator >= 1 for j in (1, 2, 3))

    lo, hi = 100000, 200000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if feasible(Fraction(mid, 100000)):
            hi = mid
        else:
            lo = mid
    return Fraction(hi, 100000)


def generate(tau):
    local = certificate()
    return dict(
        local=local,
        refinements=[refine(r) for r in local["common"] if r["decision"] == "defer"],
        golden=dict(
            vectors=[[2, 1], [1, 2]], decimal="1.61804", z="phi-1", terminal="consistent-subsets-v1"
        ),
        graph=dict(
            tau=str(tau),
            q=str(bound(tau)),
            closed=[1, 2, 3],
            credit=[[20, 52], [14, 66], [11, 77], [8, 88]],
            scale=16,
            rule="min-degree-skip-centre",
            leaf="matching-and-triples",
        ),
    )
