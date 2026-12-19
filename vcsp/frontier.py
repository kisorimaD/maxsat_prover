"""Infer a reusable family of existential tests from projection outputs.

The search never names input configurations. A table layout determines
which positions may survive as the three coefficients become zero or
positive. For each such output, charge discarded tails and credit fresh
names assigned to distinct tail-free positions. This gives bounds on the
number of internal variables for *every* block size.
"""

from itertools import product

from .core import integer
from .interfaces import synthesize
from .windows import tests_for


def anchor(rows):
    """Match as many selectors as possible to non-boundary outputs."""
    owner = {}
    supports = {}
    for i, (tail, head, _) in enumerate(rows):
        if tail < 0:
            for v in head:
                supports.setdefault(abs(v), []).append(i)

    def visit(v, used):
        for slot in supports[v]:
            if slot in used:
                continue
            used.add(slot)
            if slot not in owner or visit(owner[slot], used):
                owner[slot] = v
                return True
        return False

    for v in sorted(supports):
        visit(v, set())
    return sorted([[v, i] for i, v in owner.items()])


def routes(table):
    for triangle, region in enumerate(table["regions"]):
        for positive in product((False, True), repeat=3):
            active = [i for i, x in enumerate(positive) if x]
            rows = [row for row in region if any(row[2][i] for i in active)]
            # Every link transmits its entire opaque tail. No external
            # name has an assigned position on an unlinked output.
            yield dict(
                triangle=triangle,
                active=active,
                outputs=len(rows),
                omitted=2 - sum(tail >= 0 for tail, _, _ in rows),
                units=sum(tail < 0 and len(body) == 1 for tail, body, _ in rows),
                injection=anchor(rows),
            )


def capacities(parts, roles, slots, rates):
    """Test k hidden names, with at most k old units, at each size.

    A row (out, exceptions, fresh, units) incurs at most
    k+exceptions-fresh lost names, k-units lost credited units, and
    one of each for every further unit of decrease during cleanup.
    """
    leaf = [(0, 1, 0, 0), (1, 0, 0, 0)]
    two = leaf + [(r["outputs"], r["omitted"], len(r["injection"]), r["units"]) for r in parts]
    for ports, dirty, layouts in ((1, None, [(1, 1, 0, 0)]), (None, 1, leaf), (None, 2, two)):
        limits = []
        for m in range(3, slots + 1):
            bound = min(roles, m)
            for out, exceptions, fresh, units in layouts:
                d = m - out
                if d <= 0:
                    bound = 0
                    break
                bound = min(bound, rates[0] * d - exceptions + fresh, rates[1] * d + units)
            limits.append(max(0, bound))
        yield dict(ports=ports, dirty=dirty, maximum=limits)


def intervals(limits, roles, slots):
    """Cover certified cells with a small list of rectangular queries.

    The normalized parent has a distinct containing slot for each
    role, so requests for more roles than occupied slots are vacuous.
    """
    for row in limits:
        previous = 0
        values = row["maximum"]
        for m in range(3, slots + 1):
            largest = min(
                (k for n, k in enumerate(values, 3) if n >= m and k < n),
                default=roles,
            )
            if largest > previous:
                yield 1, largest, m, slots, row["ports"], row["dirty"]
                previous = largest


def frontier(roles=8, slots=8, rates=(2, 2)):
    """Find all certified block sizes up to the requested limits."""
    integer(roles, 1, 8)
    integer(slots, 3, 8)
    for rate in rates:
        integer(rate, 1, 2)
    table = synthesize()
    parts = list(routes(table))
    limits = list(capacities(parts, roles, slots, rates))
    return dict(
        format="vcsp-window-family-1",
        profile="weighted",
        roles=roles,
        slots=slots,
        rates=list(rates),
        table=table,
        routes=parts,
        bounds=limits,
        tests=tests_for(intervals(limits, roles, slots)),
    )
