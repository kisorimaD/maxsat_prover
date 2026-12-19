"""Small diagnostic experiments. None of their outcomes is a search input."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations

from .core import convert, rational, require
from .facts import injection
from .measure import delta
from .weighted import clean, select


def obstruction(policy):
    """Minimal simple graph with a (3,2) star at every vertex.

    A simple graph needs at least six vertices of degree five. Conversely
    its complete graph can give each role three positive incidences.
    """
    variables = list(range(1, 7))
    rows = []
    for a, b in combinations(variables, 2):
        args = tuple(x if (y - x) % len(variables) <= 3 else -x for x, y in ((a, b), (b, a)))
        rows.append((args, 1))
    f = convert("weighted", rows)
    kind, branches, record = select(f, policy["tree"], policy["pairs"], policy["projection"])
    require(kind == "split" and record["star"] == [3, 2, 0, 3, 2], "expected a uniform pivot")
    states = []
    effects = []
    for g in [f] + [g for g, _ in branches]:
        require(not clean(g)[1], "residual needs cleanup")
        support = {
            x: {j for j, c in enumerate(g.factors) if x in c.args or -x in c.args} for x in g.variables
        }
        states.append(injection(support))
        if g != f:
            effects.append(delta(f, g, policy["point"]))
    scale = 10**12
    a, b = scale, 2 * scale
    while b - a > 1:
        mid = (a + b) // 2
        if sum(Fraction(mid, scale) ** v["m"] for v in effects) <= 1:
            b = mid
        else:
            a = mid
    return dict(
        format="vcsp-obstruction-1",
        input=f.data(),
        policy=policy,
        states=states,
        price_at=str(Fraction(a, scale)),
        effects=effects,
    )


def orders():
    """Reconstruct the six comparisons on the v3 marked-position control.

    The inputs of this restricted experiment are three tests, a mark
    counter capped at two and the following elementary contact charges.
    We use the result only for comparison with the older control.
    """
    profiles = {}
    conditions = []
    for order in permutations(sorted(("unit", "collision", "ordinary"))):
        before = set(order[: order.index("ordinary")])
        old = 0 if "unit" in before else 2
        budget = [-old, -1 if order.index("unit") == 0 else -2]
        for positive in combinations_with_replacement((2, 3, 4), 3):
            for negative in combinations_with_replacement((2, 3, 4), 2):
                for remove, keep in ((positive, negative), (negative, positive)):
                    # Absent collision excludes losing a prospective
                    # mark via a second binary of the opposite polarity.
                    charges = sum(width - 1 for width in remove if width != 2 or "collision" not in before)
                    born = min(2, max(0, keep.count(2) - charges))
                    budget.append(born - old)
        conditions.append(dict(order=list(order), absent=sorted(before), vector=budget))
        profiles[order] = budget
    (best,) = [
        k for k, v in profiles.items() if all(all(a >= b for a, b in zip(v, u)) for u in profiles.values())
    ]
    prices = profiles[best]
    comparisons = [
        dict(order=list(order), improved=sum(a > b for a, b in zip(prices, scores)))
        for order, scores in profiles.items()
    ]
    return dict(order=list(best), coordinates=len(prices), trials=comparisons), conditions


def summarize_tree(policy):
    """Group identical active effects, without omitting individual roots from the policy."""
    from .optimize import point_of, witnesses
    from .policy import mass

    values = point_of(policy)
    atoms = {}
    counts = Counter()
    for path, node, variant in witnesses(policy):
        key = tuple(map(tuple, variant["worst"]))
        counts[key] += 1
        if key not in atoms:
            price = sum(mass(values, row) for row in key)
            atoms[key] = dict(
                address=path,
                cap=policy["tree"]["phases"][path[0]]["cap"],
                star=node["star"],
                pins=variant.get("pins", [[1], [-1]]),
                worst=variant["worst"],
                price=str(price),
            )
    return [
        dict(**atoms[k], multiplicity=counts[k])
        for k in sorted(atoms, key=lambda x: -rational(atoms[x]["price"]))
    ]
