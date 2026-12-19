"""Directed checks of all five-vertex conflicts and mixed paid groups."""

import json
import sys
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import ceil
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tests.vcsp_stress import optimum
from vcsp.core import Factor, Formula, rational, read, require
from vcsp.runtime import Solver
from verifier.vcsp.signed import group_domain


def conflicts(solver, stats):
    n = 5
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        rows = [[v + 1] for v in range(n)]
        for x, (a, b) in enumerate(edges, n + 1):
            rows[a].append(x)
            rows[b].append(-x)
        weights = [2**i + (mask % 17) for i in range(n)]
        f = Formula(
            "signed", tuple(Factor("and", row, w) for row, w in zip(rows, weights)), ceiling=sum(weights)
        )
        best = max(
            sum(w for i, w in enumerate(weights) if chosen >> i & 1)
            for chosen in range(1 << n)
            if not any((chosen >> a) & (chosen >> b) & 1 for a, b in edges)
        )
        answer = solver.solve(f)
        require(answer["reward"] == best, f"incorrect graph {mask}")
        stats["graphs"] += 1
        stats.update(solver.stats)


def samples(rng, k):
    groups = sorted(group_domain().items())
    for i in range(k):
        heads, n = groups[i % len(groups)]
        terms = [list(c) for c in heads]
        gates = [list(range(-1, -1 - n, -1))]
        # Add free contact positions so that the expensive skip is
        # reachable, including cases with a mixed literal in the rare OR.
        extension = rng.randint(2, 4)
        ports = list(range(n + 1, n + 1 + extension))
        if i % 5:
            for c in terms:
                c.extend(rng.sample(ports, rng.randrange(3)))
        if i % 4 == 0:
            terms[0].append(-ports[0])
        terms.extend(rng.sample(ports, rng.randint(1, extension)) for _ in range(6))
        if i % 3 == 0:
            gates[0].append(ports[0])
        if i % 7 == 0:
            gates.extend([[-v] for v in ports])
        elif i % 2 == 0:
            gates.append([-ports[0]])
        # A low-degree positive component that will often survive at a leaf.
        m = n + extension
        if i % 6 < 3:
            a, b, c = range(m + 1, m + 4)
            terms.extend([[a, b], [a, c], [b, c], [-a], [-b], [-c]])
            m += 3
        yield terms, gates, m
        # Additional independent sample with randomly placed ANDs.
        m = rng.randint(4, 8)
        terms = [[-v] for v in range(1, m + 1)]
        terms.extend([[x, x % m + 1] for x in range(1, m + 1)])
        gates = []
        names = list(range(1, m + 1))
        rng.shuffle(names)
        for group in range(0, m, 2):
            pair = names[group : group + 2]
            op = gates if rng.randrange(3) else terms
            op.append([-v for v in pair] if op is gates else pair)
        if i % 3:
            gates.append(rng.sample(names, 2))
        yield terms, gates, m
    # One extra AND conflict and exactly one affected OR with a mixed
    # port reach the conditional exposure before any large-neighbourhood
    # reduction. Random tails tend to create several additional hits.
    yield [[1], [1], [-1, 2], [-2]], [[-1, 3], [-3]], 3


def check(solver, count, seed, stats):
    rng = Random(seed)
    least = ceil(5 * rational(solver.policy["ratio"]))
    for ors, ands, n in samples(rng, count):
        signed = list(range(1, n + 1))
        rng.shuffle(signed)
        flip = {v: x * rng.choice((-1, 1)) for v, x in enumerate(signed, 1)}
        factors = []
        for op, rows in [("or", ors), ("and", ands)]:
            for c in rows:
                a = [flip[abs(x)] * (1 if x > 0 else -1) for x in c]
                rng.shuffle(a)
                w = rng.randint(1, 5) if op == "or" else rng.randint(least, least + 4)
                factors.append(Factor(op, a, w))
        rng.shuffle(factors)
        f = Formula("signed", tuple(factors), ceiling=sum(h.cost for h in factors))
        # Independent literal-set evaluation of the original signed-CNF,
        # including the AND shift. This does not call Formula.native().
        raw = [
            (h.args, int(h.cost)) if h.op == "or" else ([-x for x in h.args], -int(h.cost)) for h in factors
        ]
        opt = optimum("signed", raw, n) + sum(h.cost for h in factors if h.op == "and")
        answer = solver.solve(f)
        require(answer["reward"] == opt, f"wrong optimum {raw}")
        stats["samples"] += 1
        stats["assignments"] += 1 << n
        stats.update(solver.stats)


def triples(solver, count, seed, stats):
    rng = Random(seed + 2)
    for i in range(count):
        size = rng.randint(4, 9)
        vertices = rng.randint(3, size)
        rows = [[] for j in range(vertices)]
        costs = []
        for x in range(1, size + 1):
            v = x * rng.choice((-1, 1))
            costs.append([-v])
            for j in rng.sample(range(vertices), 3 if i % 2 else rng.choice([2, 3])):
                rows[j].append(v)
        stats["wide-rows"] += sum(len(c) > 5 for c in rows)
        gates = [Factor("or", c, rng.randint(1, 63)) for c in rows + costs if c]
        f = Formula("signed", tuple(gates), ceiling=sum(h.cost for h in gates))
        raw = [(g.args, int(g.cost)) for g in gates]
        require(solver.solve(f)["reward"] == optimum("signed", raw, size), f"incorrect triple {raw}")
        stats["triple-samples"] += 1
        stats["assignments"] += 1 << size
        stats.update(solver.stats)
    require(stats["three-contacts"] > 0 and stats["wide-rows"] > 0, "missing width ray")


def run(doc, count, seed):
    solver = Solver(doc, audit=True)
    stats = Counter()
    conflicts(solver, stats)
    check(solver, count, seed, stats)
    require(stats["weighted-leaves"] > 0 and stats["credit-pruned"] > 0, "missing OR interface")
    if doc["cut"] == 4:
        triples(solver, count, seed, stats)
        require(
            all(stats[key] for key in ["expose", "gate", "group", "reserved", "conditional-pins"]),
            f"missing group operation {stats}",
        )
    print(json.dumps(dict(ratio=doc["ratio"], seed=seed, **stats)))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("policy", nargs="+")
    cli.add_argument("--count", type=int, default=300)
    cli.add_argument("--seed", type=int, default=321)
    args = cli.parse_args()
    for path in args.policy:
        run(read(path), args.count, args.seed)
