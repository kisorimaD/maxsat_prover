"""Learn positive pin covers of small hard neighbourhoods.

The cheap assignment has one variable per disjoint positive clause.
If it fails, one falsified clause points at every selected name needed
to build a local obstruction. No search branch is supplied by hand.
"""

from fractions import Fraction
from itertools import combinations

from .core import integer, require
from .local import synthesize
from .pattern import names, template


def configurations(single):
    for width in range(1, 4 if single else 3):
        yield (tuple(range(1, width + 1)),)
    if single:
        return
    # Distinct overlapping triples. Common roles first.
    for common in (1, 2):
        yield ((1, 2, 3), tuple(range(1, common + 1)) + tuple(range(4, 7 - common)))
    for size in (1, 2, 3):
        groups = tuple(tuple(range(x, x + 3)) for x in range(1, 3 * size, 3))
        bad = tuple(-g[0] for g in groups)
        inside = [v for g in groups for v in g[1:]]
        for number in range(4 - size):
            for core in combinations(inside, number):
                for outside in range(4 - size - number):
                    fresh = tuple(range(3 * size + 1, 3 * size + 1 + outside))
                    yield groups + (bad + core + fresh,)


def learn(rows, q, *, repair=False):
    pattern = template("minones", [["or", list(c), None] for c in rows], [])
    roles = sorted(names(pattern))
    grammar = dict(literals=roles, max_pins=min(3, len(roles)), outside=[], add=[])
    allowed = None
    if repair and min(rows[-1]) < 0:
        # A move replaces one false-in-target representative and may
        # confirm representatives elsewhere. A move without a change
        # must fix one more true literal of the violated clause.
        groups = {c[0]: c[1:] for c in rows[:-1]}
        grammar.update(literals=roles + [-v for v in groups], max_pins=len(groups) + 1)

        def update(a):
            on = {v for v in a["pin"] if v > 0}
            off = [-v for v in a["pin"] if v < 0]
            extra = on - groups.keys()
            if len(extra) != 1:
                return False
            if off:
                return len(off) == 1 and extra.issubset(groups[off[0]])
            return groups.keys() <= on and extra.issubset(rows[-1])

        allowed = update
    return synthesize(pattern, grammar, q, allowed=allowed)["rule"]


def refit(cases, ceiling, scale):
    profiles = {tuple(sorted(len(a["pin"]) for a in rule["actions"])) for rule in cases}
    lo, hi = scale, int(ceiling * scale)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        q = Fraction(mid, scale)
        if all(sum(q**-v for v in p) <= 1 for p in profiles):
            hi = mid
        else:
            lo = mid
    return Fraction(hi, scale)


def policy(single=False, *, depth=None):
    """Zero depth retains the one-violation experiment as a control."""
    require(not single or depth is None, "single-clause has no conflict depth")
    if depth is not None:
        integer(depth, 0, 6)
    if not single and depth != 0:
        from .conflicts import fit

        return fit(depth)
    scope = list(configurations(single))
    q = Fraction(3)
    while True:
        cases = [learn(rows, q) for rows in scope]
        better = refit(cases, q, 10**12)
        if q == better:
            break
        q = better
    return dict(
        format="vcsp-policy-1",
        profile="minones",
        point={"k": str(q)},
        cases=cases,
        observations="positive" if single else "violated",
    )


def locate(f, single, *, separate=False):
    """Return a certified optimum or a concrete restriction of a template.

    Repeated literals are ignored, and duplicates of a positive clause
    are one obligation. Only a genuinely violated clause is exposed.
    """
    clauses = [set(c.args) for c in f.factors]
    positive = sorted({tuple(sorted(c)) for c in clauses if all(x > 0 for x in c)}, key=lambda x: (len(x), x))
    if not positive:
        return "satisfied", (), []
    a = positive[0]
    if not a:
        return "infeasible", (), []
    if single or len(a) < 3:
        return "positive", (tuple(range(1, len(a) + 1)),), list(a)
    for left, right in combinations(positive, 2):
        common = set(left).intersection(right)
        if common:
            roles = sorted(common) + sorted(set(left) - common) + sorted(set(right) - common)
            n = len(common)
            return "intersect", ((1, 2, 3), tuple(range(1, n + 1)) + tuple(range(4, 7 - n))), roles
    if separate:
        return "disjoint", positive, clauses
    selected = {c[0]: c for c in positive}
    for c in clauses:
        if any((abs(x) in selected) == (x > 0) for x in c):
            continue
        required = sorted(-x for x in c if x < 0)
        require(required, "every positive clause has a selected name")
        roles = [v for x in required for v in selected[x]]
        groups = [tuple(range(i + 1, i + 4)) for i in range(0, len(roles), 3)]
        extra = sorted({v for v in c if v > 0} - set(roles))
        roles.extend(extra)
        head = tuple(-g[0] for g in groups) + tuple(i for i, v in enumerate(roles, 1) if v in c)
        return "violated", tuple(groups + [head]), roles
    return "satisfied", (), list(selected)


def alternatives(doc, f, *, budget=None, stats=None):
    mode = doc["observations"]
    kind, key, roles = locate(f, mode == "positive", separate=mode == "conflicts")
    if kind == "disjoint":
        from .conflicts import plan

        if budget is not None and len(key) > budget:
            return "infeasible", []
        return plan(doc, key, roles, stats)
    if not key:
        return kind, roles
    (rule,) = [r for r in doc["cases"] if tuple(tuple(h) for _, h, _ in r["pattern"]["rows"]) == key]
    require(len(set(roles)) == len(roles), "coincident budget pins")
    return kind, [[roles[i - 1] for i in a["pin"]] for a in rule["actions"]]
