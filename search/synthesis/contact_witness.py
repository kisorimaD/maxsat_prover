"""Regression and minimization after the contact-order search."""
from fractions import Fraction

from synthesis.language import ROOT


def trials(solver, source, orders, point):
    from priority.solve import fields, restrict
    from synthesis.priority import cost, scenario
    paid, f = solver.clean(source)
    obs = {}
    if not f:
        return
    solver.step(f, observation=obs)
    if obs["action"] != "singleton-branch":
        return
    occ, variables = fields(f)
    contacts = []
    for x in variables:
        if len(occ[x]) == 3 and len(occ[-x]) == 1 and len(f[occ[-x][0]][0]) == 1:
            for y in variables:
                if len(occ[y])+len(occ[-y]) == 3:
                    count = len(set(occ[x]).intersection(occ[y]+occ[-y]))
                    if count:
                        contacts.append((count, x, abs(y)))
    if len({k for k, _, _ in contacts}) < 2:
        return
    rows = []
    for order in orders:
        k, x, y = min(contacts, key=lambda a: (order.index(a[0]), *a[1:]))
        children = [solver.clean(restrict(f, [v]), [y]) for v in (x, -x)]
        effects = scenario(f, children, point)
        rows.append(dict(order=order, count=k, pivot=x, neighbour=y, effects=effects,
                         offsets=[p for p, _ in children], price=str(cost(point, effects))))
    return dict(paid=paid, path=obs["path"], trials=rows)


def counterexample(solver, hypotheses, point):
    from priority.solve import read_wcnf
    # This regression fixture is accessed only after the implication
    # search. Minimise a violation without changing the applicable path.
    f = list(read_wcnf(ROOT/"tests/fixtures/priority/mixed-g5.wcnf"))
    for j, row in ((1, (1, 2, 8)), (2, (1, 3, 4)), (4, (5, 6, 9))):
        f[j] = row, f[j][1]
    orders = [h["order"] for h in hypotheses]
    rejected = {tuple(h["order"]) for h in hypotheses if not h["closed"]}

    fixed_path = None

    def violation(rows):
        result = trials(solver, rows, orders, point)
        if result and (fixed_path is None or result["path"] == fixed_path) and all(
                (Fraction(t["price"]) > 1) == (tuple(t["order"]) in rejected)
                for t in result["trials"]):
            return result
    initial = violation(f)
    if not initial:
        return None
    fixed_path = initial["path"]
    changes = []
    while True:
        previous = list(f)
        for i in reversed(range(len(f))):
            reduced = f[:i]+f[i+1:]
            if violation(reduced):
                f = reduced
                changes.append(["clause", i])
                continue
            c, w = f[i]
            for k in reversed(range(len(c))):
                reduced = list(f)
                reduced[i] = c[:k]+c[k+1:], w
                if violation(reduced):
                    f, c = reduced, reduced[i][0]
                    changes.append(["literal", i, k])
            if w > 1:
                reduced = list(f)
                reduced[i] = c, 1
                if violation(reduced):
                    f = reduced
                    changes.append(["weight", i])
        if f == previous:
            break
    text = f"p wcnf {max(abs(v) for c, _ in f for v in c)} {len(f)}\n"
    text += "".join(" ".join(map(str, (w, *c, 0)))+"\n" for c, w in f)
    return dict(initial=initial, minimized=violation(f), changes=changes, wcnf=text)
