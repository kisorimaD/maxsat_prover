# Adapted from the signed research implementation in weighted_maxsat_np.
"""Signed MaxSAT. Maximize the sum of the signed weights of satisfied clauses.

No restrictions on signs of literals. Arbitrary integer weights are supported.
The golden-ratio bound applies when every positive weight is at most every
absolute negative weight. See research-signed.md. Standard library only.
"""

from __future__ import annotations

import sys
from collections import Counter, defaultdict
from itertools import combinations


def require(ok, *message):
    if not ok:
        raise AssertionError(message)


def normalize(formula):
    constant, out = 0, []
    for row, w in formula:
        if type(w) is not int:
            raise ValueError("weights must be integers")
        clause = frozenset(row)
        if any(type(x) is not int or not x for x in clause):
            raise ValueError("invalid literal")
        if not clause or not w:
            continue
        if any(-x in clause for x in clause):
            constant += w
        else:
            out.append((clause, w))
    return constant, tuple(out)


def assign(formula, truths):
    truths = frozenset(truths)
    false = frozenset(-x for x in truths)
    require(not false & truths)
    constant, out = 0, []
    for c, w in formula:
        if not c.isdisjoint(truths):
            constant += w
        elif not c <= false:
            out.append((c - false, w))
    return constant, tuple(out)


def incidence(f):
    occ = defaultdict(list)
    for i, (c, w) in enumerate(f):
        for x in c:
            occ[x].append(i)
    return occ


def terminal(f, positives, negatives, occ, stats):
    """False constraints are consistent. The positive subformula is unate."""
    p = sum(f[i][1] for i in positives)
    cap = min((p // min(-f[i][1] for i in negatives)) if negatives else 0, len(negatives))
    # A literal marked as wanted can be made true unless it occurs in
    # a negative clause which we are requiring to be false.
    wants = {x for i in positives for x in f[i][0]}
    require(all(-x not in wants for x in wants))
    forbidden = {x: frozenset(i for i in occ[x] if f[i][1] < 0) for x in wants}
    require(all(not ({i for i in occ[-x] if f[i][1] < 0} and forbidden[x]) for x in wants))
    best = 0
    for s in range(cap + 1):
        for comb in combinations(negatives, s):
            stats["subsets"] += 1
            allow = frozenset(comb)
            cost = -sum(f[i][1] for i in allow)
            if cost > p:
                continue
            gain = sum(f[i][1] for i in positives if any(forbidden[x] <= allow for x in f[i][0]))
            best = max(best, gain - cost)
    return best


def choose(f, stats):
    """Return a list of (constant, residual), or an integer terminal value."""
    positives = [i for i, (c, w) in enumerate(f) if w > 0]
    negatives = [i for i, (c, w) in enumerate(f) if w < 0]
    occ = incidence(f)
    # Opposite positive-weight occurrences. A third occurrence of either sign
    # and either weight sign pays for the (1,2) branch.
    for x in sorted({abs(l) for i in positives for l in f[i][0]}):
        a, b = occ[x], occ[-x]
        if not (any(f[i][1] > 0 for i in a) and any(f[i][1] > 0 for i in b)):
            continue
        if len(a) + len(b) >= 3:
            stats["variable"] += 1
            return [assign(f, [x]), assign(f, [-x])]
        i, j = a[0], b[0]
        left, right = f[i], f[j]
        body = (left[0] | right[0]) - {x, -x}
        g = [c for t, c in enumerate(f) if t != i and t != j]
        g.append((body, min(left[1], right[1])))
        base, child = normalize(g)
        stats["resolution"] += 1
        return [(base + max(left[1], right[1]), child)]
    for i in negatives:
        c, w = f[i]
        # If both clauses were false, the opposite literals would both be false.
        if any(f[j][1] < 0 for x in c for j in occ[-x]):
            # Ignore a paid negative. Even if it actually stays false, charging
            # w can only lower this candidate. The other branch then covers it.
            stats["negative-conflict"] += 1
            return [(w, f[:i] + f[i + 1 :]), assign(f, {-x for x in c})]
    stats["terminal"] += 1
    return terminal(f, positives, negatives, occ, stats)


def optimum(formula, stats=None):
    if stats is None:
        stats = Counter()
    base, f = normalize(formula)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * len(f) + 300))

    def visit(g):
        stats["nodes"] += 1
        plan = choose(g, stats)
        if type(plan) is int:
            return plan
        drops = sorted(len(g) - len(child) for cost, child in plan)
        require(len(drops) in (1, 2) and drops[0] >= 1 and (len(drops) == 1 or drops[1] >= 2))
        return max(cost + visit(child) for cost, child in plan)

    return base + visit(f)


def assignment(formula, *, value_oracle=optimum):
    """Recover a maximizing assignment with at most n extra optimum queries."""
    base, f = normalize(formula)
    target = value_oracle(f)
    best = target + base
    ones = set()
    for x in sorted({abs(x) for c, w in f for x in c}):
        cost, g = assign(f, [x])
        if cost + value_oracle(g) == target:
            ones.add(x)
        else:
            cost, g = assign(f, [-x])
        f = g
        target -= cost
    require(not f and not target)
    return best, ones
