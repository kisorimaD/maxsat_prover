"""Replay the price of all zero patterns of a bounded output circuit.

A distinct old slot matched to an external name survives on the output
carrying its tail, except for at most one exception per discarded tail.
Fresh matched slots contain no such tail. On this partial matching the
next cleanup can lose at most one name per unit of decrease.
"""

from vcsp.core import fields, integer, require
from vcsp.pattern import window_key

from .predicates import validate_query
from .steps import canonical


def layouts(table, certificate=None):
    """Independently maximize disjoint fresh assignments by enumeration."""
    summaries = []
    remaining = {}
    if certificate is not None:
        require(type(certificate) is list, "missing projection cases")
        for record in certificate:
            fields(record, "triangle", "active", "outputs", "omitted", "units", "injection")
            key = canonical([record["triangle"], record["active"]])
            require(key not in remaining, "repeated zero pattern")
            remaining[key] = record
    for side, region in enumerate(table["regions"]):
        for mask in range(8):
            active = [j for j in range(3) if mask & (1 << j)]
            keep = [(t, h) for t, h, costs in region if sum(costs[j] for j in active)]
            vacant = [i for i, (t, _) in enumerate(keep) if t < 0]
            options = {()}
            for i in vacant:
                for v in map(abs, keep[i][1]):
                    options.update(
                        {
                            tuple(sorted((*pairs, (v, i))))
                            for pairs in options
                            if all(x != v and k != i for x, k in pairs)
                        }
                    )
            matched = max(map(len, options))
            unknown = len({0, 1} - {t for t, _ in keep})
            units = sum(len(keep[i][1]) == 1 for i in vacant)
            if certificate is not None:
                key = canonical([side, active])
                require(key in remaining, "missing zero pattern")
                record = remaining.pop(key)
                require(
                    integer(record["outputs"]) == len(keep)
                    and integer(record["omitted"]) == unknown
                    and integer(record["units"]) == units,
                    "invalid charge for a boundary output",
                )
                require(
                    canonical(record["injection"]) in {canonical(x) for x in options if len(x) == matched},
                    "incomplete or overlapping fresh anchors",
                )
            summaries.append((len(keep), unknown, matched, units))
    require(not remaining, "unknown projection case")
    return summaries


def permitted(summary, rate, roles, size):
    """Check all necessary effects before the first cleanup operation.

    Thereafter each additional slot of decrease funds at most one
    further loss of each kind. Both proposed rates must be at least one.
    """
    for out, lost, fresh, units in summary:
        decrease = size - out
        if decrease < 1:
            return False
        if roles + lost > fresh + rate[0] * decrease:
            return False
        if roles > units + rate[1] * decrease:
            return False
    return True


def budgets(options):
    # Unary projection: at most one external name can lose its slot.
    # A single dirty position either disappears or keeps all its names.
    one = [(0, 1, 0, 0), (1, 0, 0, 0)]
    return {
        (1, None): [(0, 1, 0, 0), (1, 1, 0, 0)],
        (None, 1): one,
        (None, 2): one + options,
    }


def guards(tests, summary):
    """Admit any proposed subinterval having a projection for every size."""
    require(type(tests) is list, "expected boundary queries")
    allowed = budgets(summary)
    conditions = []
    for query in tests:
        validate_query(query)
        require(not query["exists"] and "window" in query, "only complete window refusals")
        spec = window_key(query["window"])
        first, last, lo, hi, ports, dirty = spec
        require(2 <= lo <= hi <= 8, "window outside projection limits")
        if ports is not None and ports <= 1:
            shapes = allowed[1, None]
        else:
            require(dirty is not None and dirty <= 2, "missing output representation")
            shapes = allowed[None, max(1, dirty)]
        for m in range(max(3, lo), hi + 1):
            for r in range(first, min(last, m) + 1):
                require(permitted(shapes, (2, 2), r, m), f"unpriced block of {r} roles on {m} slots")
        conditions.append(spec)
    return tuple(conditions)


def replay(doc):
    from .interfaces import replay as interface

    fields(doc, "format", "profile", "roles", "slots", "rates", "table", "routes", "bounds", "tests")
    require(doc["profile"] == "weighted" and doc["format"] == "vcsp-window-family-1", "unknown family")
    interface(doc["table"])
    maxroles = integer(doc["roles"], 1, 8)
    maximum = integer(doc["slots"], 3, 8)
    require(type(doc["rates"]) is list and len(doc["rates"]) == 2, "wrong rates")
    rates = [integer(i, 1, 2) for i in doc["rates"]]
    shapes = layouts(doc["table"], doc["routes"])
    classes = budgets(shapes)
    expected = set()
    claims = []
    for (p, t), rows in classes.items():
        limit = []
        for m in range(3, maximum + 1):
            eligible = [r for r in range(1, min(m, maxroles) + 1) if permitted(rows, rates, r, m)]
            expected.update((m, r, p, t) for r in eligible)
            limit.append(max(eligible, default=0))
        claims.append(dict(ports=p, dirty=t, maximum=limit))
    require(canonical(doc["bounds"]) == canonical(claims), "unproved capacity")
    covered = set()
    tests = guards(doc["tests"], shapes)
    require(len(tests) == len(set(tests)), "repeated boundary test")
    for first, last, lo, hi, p, t in tests:
        require(lo >= 3 and hi <= maximum and last <= maxroles and (p, t) in classes, "wrong domain")
        covered.update((m, r, p, t) for m in range(lo, hi + 1) for r in range(first, min(last, m) + 1))
    require(covered == expected, "different set of certified block sizes")
    return dict(
        status="verified",
        scope="projection-family",
        profile="weighted",
        tests=len(tests),
        sizes=len(covered),
        forms=len(shapes),
        rates=rates,
        requires=dict(minimum_degree=3, distinct_positions=True, normalized=True),
    )
