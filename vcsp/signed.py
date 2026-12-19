"""Learn signed OR/AND splits and compose them with a certified OR solver.

Once the AND choices are fixed, reuse the weighted OR policy. The same
local cover search is used for splits, conditional pins after paying for
a gate, and full assignments of small groups with shared clauses.
"""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

from .core import Formula, encoded, rational, require
from .local import synthesize
from .pattern import template
from .weighted import clean, incidence, undo


def threshold(value):
    ratio = rational(value)
    require(0 <= ratio <= 100 and ratio.denominator <= 100, "expected ratio 0..100 with denominator <=100")
    return ratio


def fit(ratio, simple):
    """Test q^j >= j + q^-r without computing an irrational power."""
    r = threshold(ratio)
    scale = 10**12
    lo, hi = scale, 2 * scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        q = Fraction(mid, scale)
        gap = (q - 1) if simple else min(q**j - j for j in (1, 2, 3))
        if gap > 0 and gap**r.denominator * q**r.numerator >= 1 and (not simple or q * (q - 1) >= 1):
            hi = mid
        else:
            lo = mid
    return Fraction(hi, scale)


def pattern(profile, rows, private=()):
    return template(
        profile,
        [[op, list(h), str(i)] for i, (op, h) in enumerate(rows)],
        list(private),
        widths={str(i): [0, None] for i in range(len(rows))},
    )


def pins(p, q, roles, size, *, full=False, outside=()):
    grammar = dict(literals=list(roles), max_pins=size, add=[], outside=list(outside))
    allowed = (lambda a: len(a["pin"]) == size) if full else None
    return synthesize(p, grammar, q, allowed=allowed)["rule"]


def stars(cut):
    # A true OR or a false AND settles a position. Both sides include
    # at least one OR. Choose a substar even if the actual degree is high.
    for a, b in [(cut, 1), (2, 2)]:
        for i in range(1, a + 1):
            for j in range(1, b + 1):
                yield (
                    (("or", (1,)),) * i
                    + (("and", (-1,)),) * (a - i)
                    + (("or", (-1,)),) * j
                    + (("and", (1,)),) * (b - j)
                )


def group_shapes():
    # A name has two majority ORs and one minority OR after a gate
    # is paid. Enumerate multisets of nonempty heads with these counts.
    for n in (1, 2, 3):
        names = tuple(range(1, n + 1))
        heads = sorted(h for k in range(1, n + 1) for h in combinations(names, k))
        for size in range(2, 2 * n + 1):
            for body in combinations_with_replacement(heads, size):
                if Counter(x for h in body for x in h) != Counter(names * 2):
                    continue
                yield n, (tuple(-x for x in names),) + body
                if n == 2:
                    yield n, ((-1,), (-2,)) + body


def after_payment(q):
    paired = []
    for count in (2, 3):
        p = pattern("weighted", [("or", (1,))] * count + [("or", (-1, 2))], [1])
        paired.append(pins(p, q, [1, -1, -2], 2, outside=[-2]))
    groups = []
    for n, rows in group_shapes():
        p = pattern("weighted", [("or", row) for row in rows], range(1, n + 1))
        groups.append(pins(p, q, [i for x in range(1, n + 1) for i in (x, -x)], n, full=n < 3))
    return dict(paired=paired, groups=groups)


@lru_cache(maxsize=1)
def learned():
    from .policy import weighted

    return weighted()


def policy(ratio, residual=None):
    from .widths import fit as fit_widths

    if residual is None:
        residual = deepcopy(learned())
    else:
        from verifier.vcsp.bounds import replay_weighted

        replay_weighted(residual)
    require("degree4" in residual["point"], "expected four-feature OR prices")
    q = fit(ratio, False)
    cut = next(i for i in range(2, 5) if 1 / q + q**-i <= 1)
    require(cut >= 3, "use the subset program for this ratio")
    cases = [pins(pattern("signed", s), q, [1, -1], 1) for s in stars(cut)]
    return dict(
        format="vcsp-policy-1",
        profile="signed",
        point={"m": str(q)},
        ratio=encoded(threshold(ratio)),
        cases=cases,
        cut=cut,
        conflict=[["pay", 0], ["satisfy", 0]],
        payment=after_payment(q) if cut == 4 else None,
        widths=fit_widths(residual["point"], q) if cut == 4 else None,
        choice=["minimum-degree", "take-member", "skip-closed"],
        residual=residual,
    )


def incidences(f):
    """Distinguish settling an OR from falsifying an AND."""
    occ = incidence(f)
    ors = {x: [i for i in occ[x] if f.factors[i].op == "or"] for x in occ}
    mixed = {x for x in ors if ors[x] and ors.get(-x)}
    settles = {x: (len(ors[x]), len(occ[-x]) - len(ors[-x])) for x in mixed}
    return occ, ors, mixed, settles


def use(rule, roles):
    return [tuple(roles[abs(v) - 1] * (1 if v > 0 else -1) for v in a["pin"]) for a in rule["actions"]]


def choose(doc, f, occ, ors, mixed, settles):
    """Select a witnessed substar or record a sole AND that may be skipped."""
    cases = {tuple((op, h[0]) for op, h, t in r["pattern"]["rows"]): r for r in doc["cases"]}
    exposed = {}
    for v in sorted(x for x in mixed if x > 0):
        x = v if sum(settles[v]) >= sum(settles[-v]) else -v
        a, b = sum(settles[x]), sum(settles[-x])
        if b >= 2 or a >= doc["cut"]:
            sizes = (2, 2) if b >= 2 else (doc["cut"], 1)
            key = []
            for side, size in zip((1, -1), sizes):
                n = min(size, settles[x * side][0])
                key.extend([("or", side)] * n + [("and", -side)] * (size - n))
            return use(cases[tuple(key)], [x]), None
        if doc["cut"] == 4 and a >= 2 and len(ors[x]) + len(ors[-x]) == a + b:
            (rare,) = ors[-x]
            y = next((v for v in f.factors[rare].args if v != -x and v in mixed), None)
            if y is not None:
                return use(doc["payment"]["paired"][a - 2], [x, y]), None
        if len(ors[x]) + len(ors[-x]) >= 3 and a + b > len(ors[x]) + len(ors[-x]):
            # Only (3,1) with a single AND can get here. Enforcing
            # that AND satisfies the minority OR.
            (index,) = [i for i in occ[-x] if f.factors[i].op == "and"]
            (rare,) = ors[-x]
            exposed.setdefault(index, []).append((x, rare))
    return None, exposed


def group(doc, items, ors):
    names = [x for x, c in items]
    minority = (tuple(range(-1, -1 - len(items), -1)),)
    if len({c for x, c in items}) > 1:
        require(len(items) == 2, "expected two separate minority positions")
        minority = ((-1,), (-2,))
    touched = {}
    for i, x in enumerate(names, 1):
        for j in ors[x]:
            touched.setdefault(j, []).append(i)
    key = minority + tuple(sorted(map(tuple, touched.values())))
    rule = next(
        r for r in doc["payment"]["groups"] if tuple(tuple(h) for _, h, t in r["pattern"]["rows"]) == key
    )
    return use(rule, names)


def prepare(doc, f, occ, ors, mixed, exposed):
    """Either split a gate or discharge every group that can survive a skip."""
    graph = {
        i: frozenset(j for x in c.args for j in occ[-x] if f.factors[j].op == "and")
        for i, c in enumerate(f.factors)
        if c.op == "and"
    }
    choices, reserve = {}, {}
    for i, items in exposed.items():
        others = {j for x in f.factors[i].args for j in ors.get(x, ())} | graph[i]
        if len(others) >= 3:
            return ("gate", [()]), i
        if len(others) >= 2:
            for x, c in items:
                y = next((v for v in f.factors[c].args if v != -x and v in mixed), None)
                if y is not None:
                    return ("expose", use(doc["payment"]["paired"][0], [x, y])), i
            # This position has no other mixed OR name. Its credit
            # belongs to this center alone, and it cannot survive cleanup.
            reserve[i] = items[0][1]
        elif len(items) >= 3:
            return ("group", group(doc, items[:3], ors)), i
        choices[i] = group(doc, items, ors)
    require(len(reserve) == len(set(reserve.values())), "double reservation")
    return None, (graph, choices, reserve)


def select(doc, f):
    from .other import pins_child

    occ, ors, mixed, settles = incidences(f)
    splits, exposed = choose(doc, f, occ, ors, mixed, settles)
    if splits is not None:
        return "split", [pins_child(f, a) for a in splits]
    split, hit = prepare(doc, f, occ, ors, mixed, exposed)
    if not split:
        return "compatible", hit
    kind, arms = split
    gate = f.factors[hit]
    paid = Formula("signed", f.factors[:hit] + f.factors[hit + 1 :], f.offset + gate.cost, f.ceiling)
    return kind, [pins_child(f, gate.args)] + [pins_child(paid, a) for a in arms]


def cleaned(or_part, pins):
    known = or_part.variables
    return clean(or_part.restrict([x for x in pins if abs(x) in known]))


def check_credit(f, active, paid, reserved, base, credit):
    """Concrete audit of the transfer from source gates to clean slots."""
    live = base.variables
    require(
        all(live.isdisjoint(map(abs, f.factors[i].args)) for i in active | paid),
        "an AND comparison would fix a residual name",
    )
    on = {x for i in active | paid for x in f.factors[i].args}
    require(all(-x not in on for x in on), "incompatible comparison")
    for j in reserved:
        require(
            set(f.factors[j].args) & on and live.isdisjoint(map(abs, f.factors[j].args)),
            "reserved slot can survive",
        )
    first = Fraction(0)
    for h in f.factors:
        if h.op == "and":
            continue
        fail = Fraction(1, 1 << sum(abs(v) in live for v in h.args))
        first += 1 - fail
    require(first >= credit, "insufficient expected reward from free occurrences")


def solve_leaf(solver, f, ors, active, paid, fixed, reserved, limit):
    """The optimum can be compared with forcing all saved centers too."""
    from .measure import feature_vector, ratio

    stats = solver.stats
    pins = {x for i in active for x in f.factors[i].args} | fixed
    require(all(-x not in pins for x in pins), "inconsistent AND assignment")
    base, frames = cleaned(ors, pins)
    occ = incidence(base)
    require(
        all(3 <= len(occ[v]) + len(occ[-v]) <= solver.policy["cut"] for v in base.variables),
        "unexpected residual degree",
    )
    measure = solver.policy["widths"]
    if measure:
        from .widths import orientation, potential, solve

        names = orientation(base)
        credit = Fraction(potential(base, names, measure), measure["scale"])
    else:
        credit = sum(
            (Fraction(1, 2) if len(row.args) == 1 else Fraction(3, 4) for row in base.factors), Fraction(0)
        )
    if solver.audit:
        check_credit(f, active, paid, reserved, base, credit)
        if not measure:
            residual = solver.residual.point
            cost = ratio(feature_vector(base, residual), residual)
            require(cost**credit.denominator <= solver.point["m"] ** credit.numerator, "unpaid OR subproblem")
    if credit > limit:
        stats["credit-pruned"] += 1
        return None
    stats["or-leaves"] += 1
    if base.factors:
        stats["weighted-leaves"] += 1
    value, ones = solve(solver, base, names, measure) if measure else solver.residual._weighted(base)
    lifted = undo(frames, ones) | {x for x in pins if x > 0}
    if solver.audit:
        require(ors.value(lifted) == value, "wrong OR extension")
    return f.value(lifted), lifted


def compatible(solver, f, program):
    """Expose one closed neighbourhood, then forget it completely.

    A prefix carries disjoint sets of selected gates and skipped
    centers. Their union is always simultaneously satisfiable.
    """
    graph, choices, reserve = program
    if solver.trace is not None:
        solver.trace.append(
            dict(
                action="compatible",
                gates=len(graph),
                edges=sum(map(len, graph.values())) // 2,
                groups=len(choices),
                reserved=len(reserve),
            )
        )
    ors = Formula("weighted", tuple(c for c in f.factors if c.op == "or"))
    bound = max((c.cost for c in ors.factors), default=0)
    stats = solver.stats
    best = None

    def visit(left, active, paid, fixed, reserved, lost):
        nonlocal best
        stats["prefixes"] += 1
        limit = len(ors.factors) - len(reserved)
        if lost > bound * limit:
            stats["pruned"] += 1
            return
        if not left:
            budget = limit - (lost / bound if bound else 0)
            answer = solve_leaf(solver, f, ors, active, paid, fixed, reserved, budget)
            if answer is not None and (best is None or answer[0] < best[0]):
                best = answer
            return
        v = min(left, key=lambda x: (len(graph[x] & left), x))
        neighbours = (graph[v] & left) | {v}
        stats[f"neighbourhood-{min(len(neighbours), 4)}"] += 1
        if v in reserve:
            stats["reserved"] += 1
        if v in choices:
            stats["conditional-pins"] += len(choices[v])
        marked = reserved | {reserve[v]} if v in reserve else reserved
        for u in sorted(neighbours):
            visit(left - graph[u] - {u}, active | {u}, paid, fixed, marked if u == v else reserved, lost)
        for pins in choices.get(v, [()]):
            visit(left - neighbours, active, paid | {v}, fixed.union(pins), marked, lost + f.factors[v].cost)

    visit(set(graph), set(), set(), set(), set(), 0)
    require(best is not None, "missing independent AND assignment")
    return best
