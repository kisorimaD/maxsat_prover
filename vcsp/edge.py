"""Exact terminal for variables incident on at most two nonunit positions.

Project each variable onto its exposed positions, then apply the same
two-port calculus to the resulting weighted matching instance. Only
links between vertices of degree >=3 can branch.
"""

from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod

from .core import rational, require
from .offers import compile_formula, index, layouts, simplify, unroll

GRID = 10**12


@lru_cache(maxsize=2048)
def fit(edge):
    """Solve successive diagonal degree constraints with outward rounding."""
    prices = [Fraction(1)] * 3
    for p in range(3, 64):
        square = prices[-1] ** 2 / edge + 1 / edge ** (2 * p - 1)
        value = Fraction(isqrt((square.numerator * GRID**2 - 1) // square.denominator) + 1, GRID)
        if value <= prices[-1]:
            return (*prices, prices[-1])
        prices.append(value)
    raise ValueError("unsaturated terminal degree schedule")


def schedule(available):
    """Spend the available price per variable, rounding down.

    Below 1.02 no q <= 2 can pay even the seventh diagonal,
    which exceeds 6 / 1.02**13 > 4 in squared price. A provisional
    schedule there only helps price infeasible search iterates.
    """
    edge = max(Fraction(51, 50), Fraction(int(available * GRID), GRID))
    return edge, fit(edge)


def terminal(available=Fraction(23, 20)):
    """The default is only for stand-alone matching tests."""
    edge, prices = schedule(available)
    return dict(edge=str(edge), vertices=list(map(str, prices)), regions=layouts())


def potential(at, edge, factors):
    heavy = [len(group) for group in at.values() if len(group) >= 3]
    require(sum(heavy) % 2 == 0, "unresolved degree-one vertex")
    return edge ** (sum(heavy) // 2) * prod(factors[min(d, len(factors) - 1)] for d in heavy)


def bipartite(graph, left):
    """Maximum-weight bipartite matching by best alternating augmentations.

    The current matching is optimal at its cardinality. A positive
    alternating cycle would improve it. Thus the heaviest augmenting
    walk of minimum length is a simple path.
    """
    sides = {e: e if e[0] in left else e[::-1] for e in graph}
    require(all(i in left and j not in left for i, j in sides.values()), "not a bipartition")
    right = {j for _, j in sides.values()}
    chosen = set()
    while True:
        used = {x for e in chosen for x in e}
        best = {i: (0, ()) for i in left - used}
        targets = right - used
        if not best or not targets:
            return chosen
        arcs = [(j, i, -graph[e], e) if e in chosen else (i, j, graph[e], e) for e, (i, j) in sides.items()]
        for _ in range(len(left) + len(right) - 1):
            reached = dict(best)
            for x, y, w, e in arcs:
                if x not in best:
                    continue
                value, path = best[x]
                if y not in reached or reached[y][0] < value + w:
                    reached[y] = (value + w, path + (e,))
            if len(best) == len(reached) and all(t[0] == reached[v][0] for v, t in best.items()):
                break
            best = reached
        gain, path = max(
            (best[y] for y in targets if y in best), default=(0, ()), key=lambda t: (t[0], -len(t[1]))
        )
        if gain <= 0:
            return chosen
        previous = len(chosen)
        chosen.symmetric_difference_update(path)
        require(
            len(chosen) == previous + 1 and len({v for e in chosen for v in e}) == 2 * len(chosen),
            "invalid augmenting path",
        )


def dual(graph, left, matching):
    """Saturate selected edges and propagate the remaining inequalities.

    The label on a matched right endpoint is its edge weight less
    the label on its partner. A free right endpoint has label zero.
    """
    sides = {e: e if e[0] in left else e[::-1] for e in graph}
    mate = {sides[e][1]: (sides[e][0], graph[e]) for e in matching}
    prices = {x: 0 for x in left}

    def right(y):
        if y not in mate:
            return 0
        x, w = mate[y]
        return w - prices[x]

    for _ in range(len(left)):
        changed = False
        for e, (x, y) in sides.items():
            amount = graph[e] - right(y)
            if prices[x] < amount:
                prices[x] = amount
                changed = True
        if not changed:
            break
    return prices | {y: right(y) for _, y in sides.values()}


def maximum(edges, pricing, stats, audit):
    """Maximize positive gains. Audit local tables, the rank and both calls."""
    weight = rational(pricing["edge"])
    terms = tuple(map(rational, pricing["vertices"]))
    original = {tuple(sorted(e)): e for e, w in edges.items() if w > 0}

    def vertex(d):
        return terms[min(d, len(terms) - 1)]

    def solve(before, ceiling=None):
        stats["pair-visits"] += 1
        graph, offset, frames = simplify(before, pricing["regions"], stats, audit)
        at = index(graph)
        if audit:
            mass = potential(at, weight, terms)
            require(ceiling is None or mass <= ceiling, "unpaid pair state")
        high = {v for v, group in at.items() if len(group) >= 3}
        branch = max(
            (e for e in graph if high.issuperset(e)),
            key=lambda e: (sum(len(at[v]) for v in e), e),
            default=None,
        )
        if branch is None:
            if graph:
                stats["pair-bipartite"] += 1
            matching = bipartite(graph, set(at) - high)
            if audit:
                from verifier.vcsp.edge import check_dual

                check_dual(graph, matching, dual(graph, set(at) - high, matching))
        else:
            stats["pair-splits"] += 1
            skip = take = None
            if audit:
                p, s = (len(at[x]) for x in branch)
                rest = mass / (vertex(p) * vertex(s))
                skip = rest * vertex(p - 1) * vertex(s - 1) / weight
                take = rest / weight ** (p + s - 1)
                require(skip + take <= mass, "pair price exceeded")
            a = solve({e: w for e, w in graph.items() if e != branch}, skip)
            b = solve({e: w for e, w in graph.items() if set(e).isdisjoint(branch)}, take) | {branch}
            matching = max((a, b), key=lambda group: sum(graph[e] for e in group))
        after = sum(graph[e] for e in matching)
        restored, _ = unroll(frames, matching)
        if audit:
            require(
                len({x for e in restored for x in e}) == 2 * len(restored)
                and sum(before[e] for e in restored) == after + offset,
                "wrong restored matching",
            )
        return restored

    chosen = solve({e: edges[raw] for e, raw in original.items()})
    return {original[e] for e in chosen}


def close(f, pricing, stats, audit=False):
    graph, base, frames = compile_formula(f, pricing["regions"], audit)
    if audit:
        high = [len(s) for s in index(graph).values() if len(s) >= 3]
        require(
            sum(high) <= 2 * len(f.variables) and len(high) <= len(f.factors) - len(f.variables),
            "pair projection exceeds the terminal budget",
        )
    selected = maximum(graph, pricing, stats, audit)
    rest, ones = unroll(frames, selected)
    value = base - sum(graph[e] for e in selected)
    require(not rest and f.value(ones) == value, "wrong lifted two-port solution")
    return value, ones
