# Adapted from the signed research implementation in weighted_maxsat_np.
"""Sharp ratio-dependent polynomial-space construction for Signed MaxSAT.

Use local.py when the smallest penalty is at most five times the largest
reward. Above that ratio, use the additional cases and credit argument in
research-signed-frontier.md. Any integer input is accepted.
"""

from __future__ import annotations

import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

from . import local, positive, solve

require = solve.require


def common_cover(f, D, group, occ, common):
    """Match the synthesized common-minority cases. Keep at most three
    displayed pivots. Other members are ordinary hidden tail literals.
    """
    shown = group[:3]
    incident = {i for x in shown for i in occ[x] if i != D}
    heads = tuple(sorted(sum(1 << j for j, x in enumerate(shown) if x in f[i][0]) for i in incident))
    row = common[len(shown), heads]
    if row["decision"] == "defer":
        require(len(group) <= 2)
        empty = sum(f[i][0] <= set(shown) for i in incident)
        if not admissible(sorted([2 + empty] + [d for pins, d in row["paid"]])):
            return None
    c, w = f[D]
    paid = f[:D] + f[D + 1 :]
    children = [solve.assign(f, {-x for x in c})]
    for pattern, d in row["paid"]:
        pins = {x if flag == "1" else -x for x, flag in zip(shown, pattern) if flag != "*"}
        step = add(w, solve.assign(paid, pins))
        require(len(f) - len(step[1]) >= d)
        children.append(step)
    # Record the arity of the generated paid cover for diagnostics.
    return "common-" + str(len(row["paid"])), children


def phi(sets):
    big = [e for e, w in sets if len(e) == 3]
    counts = Counter(v for e in big for v in e)
    return F(len(big), 2) + sum(1 - F(1, 2**d) for d in counts.values())


def cover(p, sets, stats):
    stats["cover-nodes"] += 1
    i = next((i for i, (e, w) in enumerate(sets) if len(e) == 3), None)
    if i is None:
        stats["matching"] += 1
        return positive.matching(p, sets)
    e, w = sets[i]
    rest = sets[:i] + sets[i + 1 :]
    shorter = [(g - e, cost) for g, cost in rest if g - e]
    counts = Counter(v for t, price in sets if len(t) == 3 for v in t)
    d = max(counts[v] for v in e)
    s = sum(F(1, 2 ** counts[v]) for v in e)
    start = phi(sets)
    require(start - phi(rest) >= F(1, 2) + s)
    require(start - phi(shorter) >= F(d, 2) + 3 - s)
    stats["triple"] += 1
    return min(
        cover(p, rest, stats), w + cover({v: c for v, c in p.items() if v not in e}, shorter, stats)
    )


def residual_score(pos, pins, phi0, stats):
    """The unsimplified positive residual has singleton minorities or degree <=2."""
    paid, f = positive.restrict(pos, pins)
    while f:
        occ = positive.incidence(f)
        vs = positive.oriented(occ)
        v = next((x for x in vs if not occ[-x] or len(occ[x]) == len(occ[-x]) == 1), None)
        if v is None:
            break
        paid, f = positive.eliminate((paid, f), v)
    full = sum(w for c, w in pos)
    if not f:
        return full - paid
    require(all(positive.singleton(f, occ, x) and len(occ[x]) in (2, 3) for x in vs), f)
    units = {occ[-x][0] for x in vs}
    p = {i: w for i, (c, w) in enumerate(f) if i not in units}
    sets = [(frozenset(occ[x]), f[occ[-x][0]][1]) for x in vs]
    require(phi(sets) <= phi0 and all(e <= p.keys() for e, w in sets))
    return full - paid - cover(p, sets, stats)


def graph(f, free, protected, stats):
    """Each protected isolated vertex carries one or two special variables."""
    pos = [(tuple(sorted(c)), w) for c, w in f if w > 0]
    # Keep clause IDs stable for the map of isolated groups.
    neg = {i: (c, -w) for i, (c, w) in enumerate(f) if w < 0}
    bad = defaultdict(set)
    for i, (c, w) in neg.items():
        for l in c:
            bad[l].add(i)
    closed = {i: {i}.union(*(bad[-l] for l in c)) for i, (c, w) in neg.items()}
    require(all(closed[i] == {i} and len(g) in (1, 2) for i, g in protected.items()))
    # Unavoidable benefit of an independent random assignment to the free pivots.
    phi0 = F(0)
    slack = F(0)
    for c, w in pos:
        d = sum(abs(x) in free for x in c)
        phi0 += 1 - F(1, 2**d)
        slack += F(w, 2**d)
    if free:
        stats["free-boundary"] += 1
    total = sum(w for c, w in neg.values())
    best = None

    def visit(remaining, forced, savings, waste):
        nonlocal best
        if waste > slack:
            stats["skip"] += 1
            return
        stats["graph-nodes"] += 1
        if not remaining:
            candidate = residual_score(pos, forced, phi0, stats) - total + savings
            best = candidate if best is None else max(best, candidate)
            return
        v = min(remaining, key=lambda u: (len(remaining & closed[u]), u))
        block = remaining & closed[v]
        for u in sorted(block):
            left = remaining - closed[u]
            require(len(remaining) - len(left) >= len(block))
            c, w = neg[u]
            visit(left, forced | {-x for x in c}, savings + w, waste)
        if v not in protected:
            visit(remaining - block, forced, savings, waste + neg[v][1])
            return
        group = protected[v]
        stats["protected-" + str(len(group))] += 1
        for bits in product([0, 1], repeat=len(group)):
            if len(group) == 2 and not any(bits):
                continue
            pins = {x if flag else -x for x, flag in zip(group, bits)}
            visit(remaining - block, forced | pins, savings, waste + neg[v][1])

    visit(set(neg), set(), 0, 0)
    require(best is not None)
    return best


def easy_eliminate(f, x):
    """One pure or (1,1) positive reduction of a named variable."""
    occ = solve.incidence(f)
    a, b = occ[x], occ[-x]
    require(all(f[i][1] > 0 for i in a + b))
    if not a or not b:
        require(a or b)
        return solve.assign(f, [x if a else -x])
    require(len(a) == len(b) == 1)
    i, j = a[0], b[0]
    p, q = f[i], f[j]
    g = [row for h, row in enumerate(f) if h not in (i, j)]
    g.append(((p[0] | q[0]) - {x, -x}, min(p[1], q[1])))
    base, reduced = solve.normalize(g)
    return base + max(p[1], q[1]), reduced


def add(cost, step):
    return cost + step[0], step[1]


def choose(f, stats, common):
    occ = solve.incidence(f)
    both = {l for c, w in f if w > 0 for l in c}
    mixed = {abs(x) for x in both if -x in both}
    protected = defaultdict(list)
    rare = {}
    free = set()
    for v in sorted(mixed):
        x = v if len(occ[v]) >= len(occ[-v]) else -v
        plus, minus = occ[x], occ[-x]
        if len(plus) >= 4 or len(minus) >= 2:
            return "high", [solve.assign(f, [x]), solve.assign(f, [-x])]
        rare[v] = minus[0]
        if len(plus) == 1:
            return "resolve", [easy_eliminate(f, x)]
        negs = [i for i in plus if f[i][1] < 0]
        if len(plus) == 2 and negs:
            D = negs[0]
            c, w = f[D]
            return "pay-resolve", [
                add(w, easy_eliminate(f[:D] + f[D + 1 :], x)),
                solve.assign(f, {-l for l in c}),
            ]
        head = f[minus[0]][0] - {-x}
        y = next((y for y in head if abs(y) in mixed), None)
        if not negs:
            if y is not None:
                return "minority", [solve.assign(f, [x]), solve.assign(f, [-x, -y])]
            if len(plus) == 3:
                free.add(v)
        elif len(negs) == 1 and y is not None:
            protected[negs[0]].append(x)
        # With two negative majorities the remaining positive pivot is (1,1).

    for D, group in sorted(protected.items()):
        c, w = f[D]
        x = group[0]
        clash = any(f[i][1] < 0 for lit in c for i in occ[-lit])
        sides = {rare[abs(lit)] for lit in c if abs(lit) in mixed}
        if clash or len(sides) > 1:
            refused = solve.assign(f, {-lit for lit in c})
            paid = f[:D] + f[D + 1 :]
            y = next(l for l in f[rare[abs(x)]][0] if abs(l) != abs(x) and abs(l) in mixed)
            return "wide-refusal", [
                refused,
                add(w, solve.assign(paid, [x])),
                add(w, solve.assign(paid, [-x, -y])),
            ]
        rule = common_cover(f, D, group, occ, common)
        if rule is not None:
            return rule
    stats["graph"] += 1
    return graph(f, free, protected, stats)


def admissible(vec):
    # Compare sums of powers of q^{-1} at q = cuberoot(3). All ties here
    # are (3,3,3). For strict inequalities use a rational lower endpoint.
    return vec == [3, 3, 3] or sum(F(10000, 14422) ** d for d in vec) <= 1


def optimum(formula, common, stats=None):
    """Set deep=True for testing all high-penalty rules on any ratio."""
    if stats is None:
        stats = Counter()
    base, f = solve.normalize(formula)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10 * len(f) + 300))
    a = max((w for c, w in f if w > 0), default=1)
    b = min((-w for c, w in f if w < 0), default=5 * a + 1)
    simple = b <= 5 * a

    def visit(g):
        if simple:
            plan = local.choose(g)
            if plan is None:
                return graph(g, set(), {}, stats)
        else:
            plan = choose(g, stats, common)
        if type(plan) is int:
            return plan
        name, children = plan
        stats[name] += 1
        drops = sorted(len(g) - len(t) for w, t in children)
        require(drops[0] > 0 and (admissible(drops) or simple and drops == [1, 3]), name, drops, g)
        return max(cost + visit(t) for cost, t in children)

    return base + visit(f)
