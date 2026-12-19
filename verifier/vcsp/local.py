"""Replay a local min-plus identity by exhaustive projection.

Search is not imported. For independent positive weights the support
sets are multilinear (each slot is used once). Inclusion-minimal masks
determine the lower envelope for *all* weights, not just a finite grid.
"""

from itertools import product

from vcsp.core import INF, assignments, encoded, fields, require, truth
from vcsp.pattern import RULE, names, new_names, validate, validate_action


def boundary(pattern):
    ports = sorted(names(pattern) - set(pattern["private"]))
    tails = {t: op for op, _, t in pattern["rows"] if t is not None}
    bits = [(False, True) if pattern["tails"][t][1] != 0 else (op == "and",) for t, op in tails.items()]
    for ones in assignments(ports):
        for values in product(*bits):
            yield ones, dict(zip(tails, values))


def minimal(masks):
    return frozenset(x for x in masks if not any((y & x) == y and y != x for y in masks))


def project(pattern, action, ones, tails):
    rows = pattern["rows"]
    weights = pattern["weights"]
    if weights == "layer":
        # Subtract a common lambda = min(w) from the input gates,
        # keeping the residual on each. Check the coefficient of lambda
        # pointwise. Residuals are independent of any output selectors.
        weights = [1] * len(rows)
    if action is None:
        pins, keep, emit, extra = [], range(len(rows)), [], set()
    else:
        pins, keep, emit = action["pin"], action["keep"], action["emit"]
        extra = new_names(pattern, action)
    tests = [(rows[i][0], rows[i][1], [i]) for i in keep] + emit
    active = []
    for op, head, group in tests:
        values = [tails[rows[i][2]] for i in group if rows[i][2] is not None]
        if (op == "or" and any(values)) or (op == "and" and not all(values)):
            # An AND with a false tail always incurs the penalty.
            if op == "or":
                continue
            head, op = (), "or"
        active.append((any if op == "or" else all, head, group))
    supports = set()
    best = INF
    for inner in assignments(sorted(extra | set(pattern["private"]))):
        true = ones | inner
        if not all(truth(x, true) for x in pins):
            continue
        masks = {0}
        cost = len(inner) if weights == "hard" else 0
        for satisfied, head, group in active:
            if satisfied(truth(x, true) for x in head):
                continue
            if weights == "hard":
                cost = INF
                break
            if weights == "*":
                masks = {m | (1 << i) for m in masks for i in group}
            else:
                cost += min(weights[i] for i in group)
        if weights == "*":
            supports.update(masks)
        else:
            best = min(best, cost)
    return minimal(supports) if weights == "*" else best


def cost_rows(pattern, actions):
    """All boundary rows of syntax-checked surfaces, including optional input.

    With independent positive prices and only ORs, compute supports once
    per public assignment. A paid group offers the choice of one source.
    If any of its tails is true we can choose that source for free.
    Thus each support H becomes H minus the set of free indices. Taking
    subsets commutes with this removal, so a deleted superset is never
    needed. The read-once check is essential for the mask representation.
    """
    grouped = pattern["weights"] == "*" and all(op == "or" for op, _, _ in pattern["rows"])
    previous = None
    for ones, tails in boundary(pattern):
        if not grouped:
            yield ones, tails, [project(pattern, a, ones, tails) for a in actions]
            continue
        if previous != ones:
            previous = ones
            zero = dict.fromkeys(tails, False)
            families = [project(pattern, a, ones, zero) for a in actions]
        free = sum(1 << i for i, (_, _, t) in enumerate(pattern["rows"]) if tails.get(t))
        values = [minimal({support & ~free for support in family}) for family in families]
        yield ones, tails, values


def counterexample(left, right, count):
    if type(left) is not frozenset:
        return dict(before=encoded(left), after=encoded(right))
    # Pick a missing minimal support. Making all other slots expensive
    # realizes the difference even for strictly positive integer weights.
    s = min(left ^ right, key=lambda x: (x.bit_count(), x))
    weights = [1 if (s >> i) & 1 else count + 1 for i in range(count)]

    def cost(family):
        return min((sum(w for i, w in enumerate(weights) if mask >> i & 1) for mask in family), default=INF)

    return dict(weights=weights, before=encoded(cost(left)), after=encoded(cost(right)))


def check_syntax(pattern, actions):
    validate(pattern)
    require(type(actions) is list and actions, "missing alternative")
    legal = True
    for act in actions:
        legal &= validate_action(pattern, act)
        if pattern["weights"] == "*":
            slots = act["keep"] + [i for _, _, g in act["emit"] for i in g]
            require(len(set(slots)) == len(slots), "repeated independent weight in an output")
    return legal


def hard_boundary(pattern, actions, result):
    """Bit-parallel equality on a public hard boundary with no selectors.

    All feasible local costs are zero here. A bit is an assignment of
    the exposed ports and nonconstant tail flags in boundary() order.
    """
    ports = sorted(names(pattern))
    tails = list(dict.fromkeys(t for _, _, t in pattern["rows"] if t))
    varied = [t for t in tails if pattern["tails"][t][1] != 0]
    symbols = ports + varied
    size = 1 << len(symbols)
    all_rows = (1 << size) - 1
    masks = {t: 0 for t in tails}
    for i, symbol in enumerate(reversed(symbols)):
        width = 1 << i
        # Repeated runs of width zeros followed by width ones.
        masks[symbol] = all_rows // ((1 << width) + 1) << width
    masks[None] = 0

    def literal(x):
        return masks[x] if x > 0 else all_rows ^ masks[-x]

    def clause(head, group):
        good = 0
        for x in head:
            good |= literal(x)
        for j in group:
            good |= masks[pattern["rows"][j][2]]
        return good

    original = [clause(h, [i]) for i, (_, h, _) in enumerate(pattern["rows"])]
    before = all_rows
    for row in original:
        before &= row
    after = 0
    for a in actions:
        feasible = all_rows
        for x in a["pin"]:
            feasible &= literal(x)
        for j in a["keep"]:
            feasible &= original[j]
        for _, head, group in a["emit"]:
            feasible &= clause(head, group)
        after |= feasible
    result["rows"] = size
    if before != after:
        diff = before ^ after
        first = diff & -diff
        result.update(
            equivalent=False,
            rows=first.bit_length(),
            witness=dict(
                ports=[v for v in ports if first & masks[v]],
                tails={t: bool(first & masks[t]) for t in tails},
                before=0 if first & before else None,
                after=0 if first & after else None,
            ),
        )
    return result


def analyze(pattern, actions):
    legal = check_syntax(pattern, actions)
    symbolic = pattern["weights"] == "*"
    result = dict(
        admissible=legal,
        weights="all-positive" if symbolic else "common-layer" if pattern["weights"] == "layer" else "fixed",
        scope="local",
        rows=0,
        equivalent=True,
    )
    if (
        pattern["weights"] == "hard"
        and not pattern["private"]
        and all(not new_names(pattern, a) for a in actions)
    ):
        return hard_boundary(pattern, actions, result)
    for ones, tails, (before, *candidates) in cost_rows(pattern, [None, *actions]):
        after = minimal(set().union(*candidates)) if symbolic else min(candidates)
        result["rows"] += 1
        if before != after:
            result.update(
                equivalent=False,
                witness=dict(
                    ports=sorted(ones), tails=tails, **counterexample(before, after, len(pattern["rows"]))
                ),
            )
            break
    return result


def verify(rule):
    fields(rule, "format", "pattern", "actions")
    require(rule["format"] == RULE, "unsupported local rule")
    result = analyze(rule["pattern"], rule["actions"])
    require(result["equivalent"], f"unequal boundary costs: {result.get('witness')}")
    require(result["admissible"], "output outside profile")
    return dict(status="verified", **result)
