"""Pay for OR calls using widths and the number of unassigned incidences.

Each surviving name has one minority unit and 2 or 3 positive contacts.
Until only pairs remain, a state is just a restriction of that same formula.
The sign map is kept even when a positive contact shrinks to a singleton.
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import lcm

from .core import rational, require
from .measure import feature_vector, ratio
from .weighted import clean, incidence, undo


def root(q, scale):
    """Round a fractional power down into the rational certificate."""
    grid = 10**10
    lo, hi = grid, 2 * grid
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Fraction(mid, grid) ** scale <= q:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, grid)


def fit(point, q):
    w, a, u = (rational(point[k]) for k in ("m", "degree3", "low_units"))
    # Minimize the number of width classes, then the denominator.
    # A vertex of degree k receives 0, t, 1/2-t or 1/2. Every
    # incidence removed from it releases at least t for t<=1/6.
    for cap in range(3, 8):
        for d in range(6, 21):
            for i in range(d // 6, 0, -1):
                t = Fraction(i, d)
                scale = lcm(2**cap, t.denominator)
                h = scale // 2
                step = int(scale * t)
                if (w * a * u) ** scale > q ** (h - step):
                    continue
                widths = [scale - (scale >> min(n, cap)) for n in range(cap + 2)]
                drops = [(widths[n] - widths[n - 1], widths[n] + step * (n - 1)) for n in range(1, cap + 2)]
                # Reject implausible rates cheaply, then check every sum exactly.
                if any(
                    float(q) ** (-(h + 3 * x) / scale) + float(q) ** (-(h + 3 * y) / scale) > 1.0000001
                    for x, y in drops
                ):
                    continue
                atom = root(q, scale)
                if atom ** (h - step) < w * a * u or atom ** widths[2] < w:
                    continue
                if all(
                    atom ** (-h - sum(x for x, y in triples)) + atom ** (-h - sum(y for x, y in triples)) <= 1
                    for triples in combinations_with_replacement(drops, 3)
                ):
                    return dict(
                        atom=str(atom), width=widths[:-1], contacts=[0, step, h - step, h], scale=scale
                    )
    raise ValueError("no compatible three-contact measure")


def orientation(f):
    names = {-g.args[0] for g in f.factors if len(g.args) == 1}
    require(
        {abs(x) for x in names} == f.variables and len(names) == len(f.variables),
        "missing distinct minority units",
    )
    require(
        all(len(row.args) == 1 or names.issuperset(row.args) for row in f.factors),
        "mixed position in a three-contact state",
    )
    return names


def potential(f, names, measure):
    occ = incidence(f)
    charge = measure["contacts"]
    width = measure["width"]
    return sum(charge[len(occ[x])] for x in names) + sum(
        width[min(len(row.args), len(width) - 1)] for row in f.factors if row.args[0] in names
    )


def solve(solver, base, names, measure):
    """Branch on an actual three-contact name. Hand all pairs to Weighted."""
    atom = rational(measure["atom"])
    nested = solver.residual

    def visit(f, free):
        occ = incidence(f)
        pivot = next((x for x in sorted(free) if len(occ[x]) == 3), None)
        if pivot is None:
            leaf, frames = clean(f, audit=solver.audit)
            if solver.audit:
                value = ratio(feature_vector(leaf, nested.point), nested.point)
                require(value <= atom ** potential(f, free, measure), "unpaid pair remainder")
            answer, ones = nested._weighted(leaf)
            return answer, undo(frames, ones)
        solver.stats["three-contacts"] += 1
        left, right = f.restrict([-pivot]), f.restrict([pivot])
        rest = free - {pivot}
        if solver.audit:
            old = potential(f, free, measure)
            a, b = (old - potential(g, rest, measure) for g in (left, right))
            require(atom**-a + atom**-b <= 1, "unpaid three-contact step")
        no, x = visit(left, rest)
        yes, y = visit(right, rest)
        if yes < no:
            return yes, y | ({pivot} if pivot > 0 else set())
        return no, x | ({-pivot} if pivot < 0 else set())

    return visit(base, names)
