# Adapted from the signed research implementation in weighted_maxsat_np.
"""Positive residuals only. Clause weights retain their original domain."""

from collections import defaultdict

from priority.solve import cover

from .solve import require


def matching(p, sets):
    return cover(p, sets)


def normalize(clauses):
    out, paid = [], 0
    for clause, w in clauses:
        if type(w) is not int or w <= 0:
            raise ValueError("weights must be positive integers")
        c = set(clause)
        if any(type(x) is not int or not x for x in c):
            raise ValueError("invalid literal")
        if not c:
            paid += w
        elif not any(-x in c for x in c):
            out.append((tuple(sorted(c)), w))
    return paid, tuple(out)


def restrict(formula, truths):
    truths = set(truths)
    require(not any(-x in truths for x in truths))
    return normalize(
        (tuple(x for x in c if -x not in truths), w) for c, w in formula if truths.isdisjoint(c)
    )


def incidence(formula):
    occ = defaultdict(list)
    for i, (clause, _) in enumerate(formula):
        for x in clause:
            occ[x].append(i)
    return occ


def oriented(occ):
    """For each present variable, return a literal with the majority sign."""
    vs = sorted(set(map(abs, occ)))
    return tuple(v if len(occ[v]) >= len(occ[-v]) else -v for v in vs)


def singleton(f, occ, x):
    return len(occ[-x]) == 1 and len(f[occ[-x][0]][0]) == 1


def eliminate(child, v):
    """Apply one pure / (1,1) reduction if the variable permits it."""
    cost, f = child
    occ = incidence(f)
    p, n = occ[v], occ[-v]
    if not p or not n:
        if not p and not n:
            return child
        add, g = restrict(f, [v if p else -v])
        return cost + add, g
    if len(p) != 1 or len(n) != 1:
        return child
    i, j = p[0], n[0]
    a, b = f[i], f[j]
    body = tuple(x for x in a[0] + b[0] if abs(x) != abs(v))
    raw = [c for k, c in enumerate(f) if k not in (i, j)]
    raw.append((body, min(a[1], b[1])))
    add, g = normalize(raw)
    return cost + add, g
