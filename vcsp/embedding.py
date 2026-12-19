"""Bind a transition to a concrete open neighbourhood and instantiate children."""

from itertools import permutations

from .core import INF, Factor, Formula, assignments, fields, integer, require, total
from .pattern import names, new_names


def lit(binding, x):
    return binding[abs(x)] * (1 if x > 0 else -1)


def inspect(formula, pattern, match, outside=()):
    """Check *one* witness without relying on candidate enumeration."""
    fields(match, "roles", "positions")
    rows, coords = pattern["rows"], match["positions"]
    keys = sorted(names(pattern))
    require(formula.profile == pattern["profile"], "wrong input language")
    require(
        type(coords) is list
        and len(coords) == len(rows)
        and len(set(coords)) == len(coords)
        and all(integer(i, 0, len(formula.factors) - 1) >= 0 for i in coords),
        "bad slot binding",
    )
    values = match["roles"]
    require(
        type(values) is list
        and len(values) == len(keys)
        and all(type(v) is int and v and (v > 0 or formula.profile != "minones") for v in values),
        "invalid role map",
    )
    binding = dict(zip(keys, values))
    inner = {abs(binding[v]) for v in pattern["private"]}
    # Identifications among ports restrict the already verified boundary.
    # Min-Ones charges free names at the outer level, once per actual
    # variable. Private names and their costs must remain independent.
    public = [abs(binding[x]) for x in keys if x not in pattern["private"]]
    require(
        len(inner) == len(pattern["private"])
        and inner.isdisjoint(public)
        and (formula.profile == "minones" or len(public) == len(set(public))),
        "role collision",
    )
    tails = {}
    seen = set()
    for i, ((op, args, t), pos) in enumerate(zip(rows, coords)):
        row = formula.factors[pos]
        require(row.op == op, "operator mismatch")
        if pattern["weights"] in ("*", "layer"):
            require(row.cost != INF, "expected positive soft gate")
        elif pattern["weights"] == "hard":
            require(row.cost == INF, "expected hard gate")
        else:
            require(row.cost == pattern["weights"][i], "different fixed weight")
        rest = list(row.args)
        for x in args:
            v = lit(binding, x)
            require(v in rest, "literal absent")
            rest.remove(v)
        tail = tuple(sorted(rest))
        require(inner.isdisjoint(map(abs, tail)), "private variable hidden by boundary")
        if t is None:
            require(not tail, "unexpected tail")
        else:
            lo, hi = pattern["tails"][t]
            require(lo <= len(tail) and (hi is None or len(tail) <= hi), "bad width")
            require(tails.setdefault(t, tail) == tail, "inconsistent shared tail")
        seen.add(pos)
    external = set()
    for i, row in enumerate(formula.factors):
        if i not in seen:
            require(inner.isdisjoint(map(abs, row.args)), "external private occurrence")
            if row.op == "or":
                external.update(row.args)
    require(all(lit(binding, x) in external for x in outside), "missing outside occurrence")
    return binding, tails


def matches(formula, pattern, outside=(), *, flips=True):
    """Extend slot bindings, allowing Min-Ones ports to coincide."""
    if formula.profile != pattern["profile"]:
        return
    rows = pattern["rows"]
    private = set(pattern["private"])
    factors = formula.factors
    degree = {}
    for c in factors:
        for x in c.args:
            degree[abs(x)] = degree.get(abs(x), 0) + 1
    counts = {x: sum(x in row or -x in row for _, row, _ in rows) for x in private}
    options = []
    for op, args, t in rows:
        lo, hi = pattern["tails"][t] if t else (0, 0)
        options.append(
            [
                i
                for i, c in enumerate(factors)
                if c.op == op
                and len(c.args) >= len(args) + lo
                and (hi is None or len(c.args) <= len(args) + hi)
            ]
        )
    order = sorted(range(len(rows)), key=lambda i: (len(options[i]), -len(rows[i][1])))
    slots = [None] * len(rows)
    roles = sorted(names(pattern))

    def visit(step, binding):
        if step == len(rows):
            witness = dict(roles=[binding[x] for x in roles], positions=slots.copy())
            try:
                inspect(formula, pattern, witness, outside)
            except ValueError:
                return
            yield witness
            return
        i = order[step]
        _, body, _ = rows[i]
        for j in options[i]:
            if j in slots:
                continue
            available = list(factors[j].args)
            pending = [x for x in body if abs(x) not in binding]
            known = [lit(binding, x) for x in body if abs(x) in binding]
            if any(known.count(x) > available.count(x) for x in set(known)):
                continue
            for x in known:
                available.remove(x)
            used = {abs(v) for x, v in binding.items() if x in private or formula.profile != "minones"}
            public = {abs(v) for x, v in binding.items() if x not in private}
            available = [x for x in available if abs(x) not in used]
            for perm in permutations(available, len(pending)):
                if formula.profile != "minones" and len(set(map(abs, perm))) != len(pending):
                    continue
                add = {abs(x): (v if x > 0 else -v) for x, v in zip(pending, perm)}
                if any(
                    (v < 0 and (not flips or formula.profile == "minones"))
                    or (x in private and (counts[x] != degree[abs(v)] or abs(v) in public))
                    for x, v in add.items()
                ):
                    continue
                slots[i] = j
                yield from visit(step + 1, binding | add)
                slots[i] = None

    yield from visit(0, {})


def instantiate(formula, pattern, action, match, outside=()):
    """Restrict the whole residual once, including gates outside the block."""
    binding, tails = inspect(formula, pattern, match, outside)
    pos = match["positions"]
    occupied = formula.variables
    fresh = max(occupied, default=0) + 1
    binding.update({x: i for i, x in enumerate(sorted(new_names(pattern, action)), fresh)})
    pins = frozenset(lit(binding, x) for x in action["pin"])
    require(not any(-x in pins for x in pins), "aliased pins contradict")
    erase = set(pos) - {pos[i] for i in action["keep"]}
    result = [c for i, c in enumerate(formula.factors) if i not in erase]
    layer = None
    if pattern["weights"] == "layer":
        layer = min(formula.factors[i].cost for i in pos)
        for i in sorted(erase):
            c = formula.factors[i]
            if c.cost > layer:
                result.append(Factor(c.op, c.args, c.cost - layer))
    for op, head, group in action["emit"]:
        args = [lit(binding, x) for x in head]
        tags = [pattern["rows"][i][2] for i in group]
        for tag in dict.fromkeys(tags) if layer is not None else tags:
            args.extend(tails.get(tag, ()))
        weight = (
            layer if layer is not None else min((formula.factors[pos[i]].cost for i in group), default=INF)
        )
        result.append(Factor(op, args, weight))
    offset, factors = [formula.offset], []
    if formula.profile == "minones":
        offset.append(sum(x > 0 for x in pins))
    for f in result:
        charge, g = f.restrict(pins)
        offset.append(charge)
        if g is not None:
            factors.append(g)
    return Formula(formula.profile, tuple(factors), total(offset), formula.ceiling)


def restore(formula, pattern, action, match, child_ones):
    """Choose original private values afresh, drop selectors and restore pinned ports."""
    binding, _ = inspect(formula, pattern, match)
    pins = {lit(binding, x) for x in action["pin"]}
    inner = {abs(binding[x]) for x in pattern["private"]}
    rest = ((set(child_ones) & formula.variables) | {x for x in pins if x > 0}) - inner
    return min((rest | chosen for chosen in assignments(sorted(inner))), key=formula.value)
