"""Concrete counterexamples and stress tests for Weighted priorities."""

from fractions import Fraction as F
from math import prod
from pathlib import Path

from priority.solve import BASES, features, fields, read_wcnf, restrict

FIX = Path(__file__).resolve().parents[1] / "tests/fixtures/priority"


def ring(n, weighted=False):
    block = read_wcnf(FIX / "five-0.wcnf")

    def var(i, x):
        return i + 1 if x == 1 else n + 10 * i + x - 1

    for i in range(n):
        for c, w in block:
            yield (
                tuple(
                    (1 if x > 0 else -1) * var((i + 1) % n if c == (2, 10) and x == 10 else i, abs(x))
                    for x in c
                ),
                w if weighted else 1,
            )


def trace(f, children, bases=BASES):
    effects = [[x - y for x, y in zip(features(g), features(f))] for _, g in children]
    ratio = sum(prod(x**p for x, p in zip(bases, e)) for e in effects)
    return dict(
        drops=[-e[0] for e in effects],
        effects=effects,
        offsets=[p for p, g in children],
        ratio=str(ratio),
    )


def pivot(s, f, x, y=None):
    return trace(f, [s.clean(restrict(f, [z]), () if y is None else (y,)) for z in (x, -x)])


def active(s, rows, bases):
    answer = {}
    for name in ("five-0", "mixed-g5", "cubic-4-3"):
        _, f = s.clean(read_wcnf(FIX / (name + ".wcnf")))
        rule, children = s.step(f)
        t = trace(f, children, bases)
        ids = [
            r["id"]
            for r in rows
            if r["kind"] == "branch" and [e["powers"] for e in r["effects"]] == t["effects"]
        ]
        if not ids:
            raise ValueError("unmatched concrete effect")
        answer[name] = dict(rule=rule, nodes=ids, **t)
    return answer


def repeat(s, depth):
    expected = [[-5, 0, 8, 0, 0, 0], [-1, 0, 0, 0, 0, 0]]

    def walk(f, k):
        if not k:
            return 0
        rule, kids = s.step(f)
        if rule != "five-singleton" or trace(f, kids)["effects"] != expected:
            raise ValueError("ring changed")
        return 1 + sum(walk(g, k - 1) for _, g in kids)

    runs = {}
    for n in range(min(2, depth), depth + 1):
        _, f = s.clean(tuple(ring(n)))
        runs[n] = walk(f, n)
    nodes = runs[depth]
    variants = {}
    for weighted in (False, True):
        for swap in (False, True):
            perm = {1: 12, 12: 1} if swap else {}
            _, g = s.clean(
                [
                    (tuple((1 if x > 0 else -1) * perm.get(abs(x), abs(x)) for x in c), w)
                    for c, w in ring(3, weighted)
                ]
            )
            variants[f"weighted={weighted},rename={swap}"] = {str(x): pivot(s, g, x) for x in (1, 12)}
    _, g = s.clean(list(ring(3)))
    name, children = s.best_branch(g, *s.step(g))
    return dict(
        nodes=nodes,
        depth=depth,
        runs=runs,
        variants=variants,
        probe=dict(rule=name, **trace(g, children)),
        stronger_bound="open",
        fallback="weighted-priority-v2",
    )


def contact(s):
    from .features import grammar
    from .policy import contact_orders, orders

    # Move the second contact of triple 2 to the centre, preserving degrees.
    f = list(read_wcnf(FIX / "mixed-g5.wcnf"))
    for i, c in [(1, (1, 2, 8)), (2, (1, 3, 4)), (4, (5, 6, 9))]:
        f[i] = (c, f[i][1])
    _, f = s.clean(f)
    occ, vs = fields(f)
    hits = {}
    for x in vs:
        if len(occ[x]) != 3 or len(occ[-x]) != 1 or len(f[occ[-x][0]][0]) != 1:
            continue
        for y in vs:
            if len(occ[y]) + len(occ[-y]) != 3:
                continue
            n = len(set(occ[x]) & set(occ[y] + occ[-y]))
            if n:
                hits[n, x, y] = pivot(s, f, x, y)
    trials = []
    for order in contact_orders():
        n, x, y = min(hits, key=lambda key: (order.index(key[0]), *key[1:]))
        trials.append(dict(order=order, centre=x, neighbour=y, **hits[n, x, y]))
    if not F(trials[0]["ratio"]) > 1 >= F(trials[1]["ratio"]):
        raise ValueError("missing priority counterexample")
    valid = orders((2, 1), ((2, (1,)),))
    return dict(
        trials=trials,
        retained=valid,
        proof="singleton-v1",
        alternatives={str(k): v for k, v in hits.items()},
        wcnf="p wcnf 11 23\n" + "".join(" ".join(map(str, [w, *c, 0])) + "\n" for c, w in f),
        ranking={str(a): a.evaluate(f) for a in grammar() if a.proof_scope() == "ranking-only"},
    )
