"""Small global strategies in the Min-Ones and signed profiles."""

from itertools import combinations

from .core import INF, Factor, Formula, encoded, rational, require
from .hard import alternatives
from .hard import policy as minones_policy
from .local import synthesize
from .pattern import RULE, action, template
from .reduce import apply, lift, project
from .weighted import incidence

__all__ = ["minones_policy", "signed_policy", "solve"]


def signed_policy(ratio=0, *, simple=False, residual=None):
    """ratio=0 admits arbitrary rewards, otherwise min(AND) >= ratio * max(OR)."""
    from .signed import fit, policy, threshold

    ratio = threshold(ratio)
    if not simple and ratio > 1:
        return policy(ratio, residual)
    require(residual is None, "the subset strategy needs no OR solver")
    rules = []
    for gate, sign in (("or", 1), ("or", -1), ("and", 1), ("and", -1)):
        p = template(
            "signed",
            [["or", [1], "a"], ["or", [-1], "b"], [gate, [sign], "c"]],
            [],
            widths={t: [0, None] for t in "abc"},
        )
        result = synthesize(p, dict(literals=[1, -1], max_pins=1, add=[], outside=[]), 2)
        rules.append(result["rule"])
    p = template("signed", [["or", [1], "a"], ["or", [-1], "b"]], [1], widths={t: [0, None] for t in "ab"})
    projection = dict(format=RULE, pattern=p, actions=[action(p, keep=[], emit=[["or", [], [0, 1]]])])
    # Fit the base for (1,2), and the terminal at the same time. For
    # ratio r>=1 the terminal needs (1+1/q^r) <= q.
    q = fit(ratio, True)
    return dict(
        format="vcsp-policy-1",
        profile="signed",
        point=dict(m=str(q)),
        ratio=encoded(ratio),
        cases=rules,
        pair=projection,
        conflict=[["pay", 0], ["satisfy", 0]],
    )


def accepts(f, r):
    r = rational(r)
    maximum = max((c.cost for c in f.factors if c.op == "or"), default=0)
    return all(c.cost >= r * maximum for c in f.factors if c.op == "and")


def terminal(f, r, stats):
    """Enumerate skipped ANDs. Cost of skipping s is at least r*s max OR."""
    all_and = [g for g in f.factors if g.op == "and"]
    wants = {v for g in f.factors if g.op == "or" for v in g.args}
    require(all(-v not in wants for v in wants), "mixed OR in terminal")
    limit = len(all_and) if not r else min(len(all_and), (len(f.factors) - len(all_and)) // r)
    best = INF, None
    for s in range(limit + 1):
        for skipped in combinations(range(len(all_and)), s):
            stats["subsets"] += 1
            pins = {x for j, g in enumerate(all_and) if j not in skipped for x in g.args}
            require(all(-v not in pins for v in pins), "mixed AND in terminal")
            yes = {v for v in pins | wants if v > 0 and -v not in pins}
            score = f.value(yes)
            if score < best[0]:
                best = score, yes
    return best


def signed_plan(doc, f):
    for i, g in enumerate(f.factors):
        if not g.args or len(set(map(abs, g.args))) != len(g.args):
            values = set(g.args)
            if any(-v in values for v in values):
                pay = g.cost if g.op == "and" else 0
                kept = ()
            else:
                pay = 0 if values or g.op == "and" else g.cost
                kept = (Factor(g.op, tuple(sorted(values)), g.cost),) if values else ()
            child = Formula("signed", f.factors[:i] + f.factors[i + 1 :] + kept, f.offset + pay, f.ceiling)
            return "normalize", [(child, set)]
    if "residual" in doc:
        from .signed import select

        return select(doc, f)
    occ = incidence(f)
    for x in sorted(f.variables):
        a, b = occ[x], occ[-x]
        pos, neg = [[i for i in rows if f.factors[i].op == "or"] for rows in (a, b)]
        if not (pos and neg):
            continue
        if len(a + b) == 2:
            move = next(project(f, a + b, [x]))
            return "projection", [(apply(f, move), lambda xs: lift(f, move, xs))]
        other = next(i for i in a + b if i not in (pos[0], neg[0]))
        spec = [f.factors[other].op, [1 if other in a else -1]]
        proof = next(row for row in doc["cases"] if row["pattern"]["rows"][2][:2] == spec)
        return "split", [pins_child(f, [v * x for v in branch["pin"]]) for branch in proof["actions"]]
    for i, g in enumerate(f.factors):
        if g.op != "and" or not any(f.factors[j].op == "and" for x in g.args for j in occ[-x]):
            continue
        # The paid branch may overpay on a satisfying assignment. The
        # other branch then realizes that assignment at the original price.
        calls = []
        for what, _ in doc["conflict"]:
            if what == "pay":
                child = Formula(f.profile, f.factors[:i] + f.factors[i + 1 :], f.offset + g.cost, f.ceiling)
                calls.append((child, set))
            else:
                calls.append(pins_child(f, g.args))
        return "conflict", calls
    return "terminal", []


def pins_child(f, pins):
    return f.restrict(pins), lambda xs: set(xs) | {v for v in pins if v > 0}


def solve(solver, root, k):
    doc = solver.policy
    hard = root.profile == "minones"
    q = solver.point["k" if hard else "m"]
    r = rational(doc.get("ratio", 0))
    require(hard or accepts(root, r), "signed reward ratio outside policy")

    def visit(f):
        solver.stats["calls"] += 1
        if f.offset == INF or (hard and f.offset > k):
            return INF, None
        if hard:
            kind, candidates = alternatives(doc, f, budget=k - f.offset, stats=solver.stats)
            if kind == "satisfied":
                solver.stats["terminal"] += 1
                cost = f.offset + len(candidates)
                require(f.value(set(candidates)) == cost, "invalid lower-bound witness")
                return (cost, set(candidates)) if cost <= k else (INF, None)
            if kind == "infeasible":
                return INF, None
            calls = (pins_child(f, pins) for pins in candidates)
            if kind != "conflicts":
                calls = list(calls)
        else:
            kind, calls = signed_plan(doc, f)
            if kind == "compatible":
                from .signed import compatible

                solver.stats["compatible"] += 1
                return compatible(solver, f, calls)
            if not calls:
                solver.stats["terminal"] += 1
                return terminal(f, r, solver.stats)

        def charge(children):
            if hard:
                return sum(q ** (-int(g.offset - f.offset)) for g, _ in children if g.offset != INF)
            return sum(q ** (len(g.factors) - len(f.factors)) for g, _ in children)

        price = candidates.price(q) if kind == "conflicts" else charge(calls)
        require(price <= 1, "mass exceeds certificate")
        for key, alt, _ in solver.bindings(f):
            if not hard and any(not accepts(g, r) for g, _ in alt):
                continue
            cost = charge(alt)
            if cost < price:
                kind, calls, price = key, alt, cost
        solver.stats[kind] += 1
        if solver.trace is not None:
            solver.trace.append(dict(action=kind, ratio=str(price)))
        best = INF, None
        spent = 0
        for g, recover in calls:
            if kind == "conflicts":
                spent += charge([(g, recover)])
            value, ones = visit(g)
            if value < best[0]:
                best = value, recover(ones)
        require(spent <= price, "replayed calls exceed their price")
        if solver.audit and best[1] is not None:
            require(f.value(best[1]) == best[0], "invalid witness")
        return best

    return visit(root)
