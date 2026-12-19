"""Check monotone two-port rewrites and the residual matching recurrence."""

from vcsp.core import fields, integer, rational, require


def check_dual(graph, matching, labels):
    """Nonnegative vertex prices bound the gain of *any* matching."""
    names = {x for e in graph for x in e}
    require(set(labels) == names and all(t >= 0 for t in labels.values()), "bad vertex cover prices")
    require(
        len({x for e in matching for x in e}) == 2 * len(matching) and set(matching) <= set(graph),
        "conflicting pair choice",
    )
    require(all(labels[a] + labels[b] >= w for (a, b), w in graph.items()), "uncovered offer")
    require(sum(labels.values()) == sum(graph[e] for e in matching), "nonzero matching gap")


def verify_layouts(regions):
    require(type(regions) is list and len(regions) == 2, "need both triangles of the square")
    for z, coefficients in enumerate(regions):
        require(type(coefficients) is list and len(coefficients) == 4, "expected four available primitives")
        for row in coefficients:
            require(
                type(row) is list and len(row) == 3 and all(integer(v, 0, 1) >= 0 for v in row),
                "invalid offer price",
            )
        require(not any(coefficients[2]) or not any(coefficients[3]), "two competing interaction types")
        # A map linear in the three nonnegative coefficients agrees on the
        # whole region iff it agrees at each generator.
        for j, corner in enumerate(((0, z, z, 1), (0, 1, 0, 1), (0, 0, 1, 1))):
            a, b, link, shared = (row[j] for row in coefficients)
            for allowed in range(4):
                value = a * int(allowed in (1, 3)) + b * int(allowed in (2, 3))
                value += link * int(allowed == 3) + shared * int(allowed != 0)
                require(value == corner[allowed], "wrong availability table")


def check(pricing, q, a, u):
    fields(pricing, "edge", "vertices", "regions")
    verify_layouts(pricing["regions"])
    edge = rational(pricing["edge"])
    require(1 < edge <= q * a * u, "initial pair price exceeds a unit variable")
    require(
        type(pricing["vertices"]) is list and 4 <= len(pricing["vertices"]) <= 64, "invalid vertex schedule"
    )
    r = list(map(rational, pricing["vertices"]))
    require(r[:3] == [1, 1, 1] and r == sorted(r) and r[-1] == r[-2] <= q, "invalid vertex bound")
    prices = []
    # Only a high-high edge can branch. On rejection it loses its
    # two heavy incidences. On selection, every other incidence also
    # removes one at the opposite heavy endpoint, possibly after
    # eliminating a leaf. A triangle through a degree-two vertex would
    # already have matched a shrinking two-port rewrite.
    for p in range(3, len(r)):
        for s in range(3, p + 1):
            skip = r[p - 1] * r[s - 1] / edge
            use = 1 / edge ** (p + s - 1)
            prices.append((skip + use) / (r[p] * r[s]))
    # Beyond saturation skip is constant and selection gets cheaper.
    require(max(prices) <= 1, "terminal exceeds parent")
    return dict(pairs=len(prices), maximum=str(max(prices)), boundary_rows=8)
