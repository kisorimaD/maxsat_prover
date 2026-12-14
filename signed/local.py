# Adapted from the signed research implementation in weighted_maxsat_np.
from . import solve


def choose(f):
    occ = solve.incidence(f)
    positives = [(i, c) for i, (c, w) in enumerate(f) if w > 0]
    unate = {x for i, c in positives for x in c}
    mixed = {abs(x) for x in unate if -x in unate}
    for v in sorted(mixed):
        x = v if len(occ[v]) >= len(occ[-v]) else -v
        plus, minus = occ[x], occ[-x]
        total = len(plus) + len(minus)
        if total >= 4:
            return "high", [solve.assign(f, [x]), solve.assign(f, [-x])]
        if total == 2:
            i, j = plus[0], minus[0]
            a, b = f[i], f[j]
            body = (a[0] | b[0]) - {x, -x}
            base, g = solve.normalize(
                [row for h, row in enumerate(f) if h not in (i, j)] + [(body, min(a[1], b[1]))]
            )
            return "resolve", [(base + max(a[1], b[1]), g)]
        solve.require(len(plus) == 2 and len(minus) == 1)
        paid = next((i for i in plus if f[i][1] < 0), None)
        if paid is not None:
            # Paying D up front leaves just a positive (1,1) pivot.
            c, w = f[paid]
            i = next(i for i in plus if i != paid)
            j = minus[0]
            a, b = f[i], f[j]
            body = (a[0] | b[0]) - {x, -x}
            base, g = solve.normalize(
                [row for h, row in enumerate(f) if h not in (i, j, paid)] + [(body, min(a[1], b[1]))]
            )
            return "pay-resolve", [(w + max(a[1], b[1]) + base, g), solve.assign(f, {-x for x in c})]
        # All three occurrences of x have positive weight. A second mixed
        # variable in its minority clause witnesses a distinct extra drop.
        head = f[minus[0]][0] - {-x}
        y = next((a for a in head if abs(a) in mixed), None)
        if y is not None:
            return "minority", [solve.assign(f, [x]), solve.assign(f, [-x, -y])]
    return None
