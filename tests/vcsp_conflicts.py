"""Independent truth-vector check of entire composed Min-Ones covers."""

import json
import sys
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from vcsp.core import convert, rational, read, require
from vcsp.hard import alternatives
from vcsp.runtime import Solver
from verifier.vcsp.dispatch import verify


def masks(n):
    size = 1 << n
    all_rows = (1 << size) - 1
    values = {}
    for i in range(n):
        low = 1 << (1 << i)
        values[i + 1] = all_rows // (low + 1) * low
        values[-(i + 1)] = all_rows ^ values[i + 1]
    population = [0] * (n + 1)
    for i in range(size):
        population[i.bit_count()] |= 1 << i
    return values, all_rows, population


def cases(rng, count):
    # Exhaust every pair of side clauses of width <=3 on two triples,
    # including tautologies and repeated names (via shorter clauses).
    two = [(1, 2, 3), (4, 5, 6)]
    names = [1, 2, 3, 4, 5, 6, -1, -2, -3, -4, -5, -6]
    extra = [c for k in (1, 2, 3) for c in combinations(names, k) if min(c) < 0]
    for i, first in enumerate(extra):
        for second in extra[i:]:
            yield 6, two + [first, second], False
    for _ in range(count):
        b = rng.choice([2, 3, 4])
        n = 3 * b + rng.randrange(3)
        labels = rng.sample(range(1, n + 1), n)
        triples = [tuple(labels[i : i + 3]) for i in range(0, b * 3, 3)]
        rows = triples[:]
        for _ in range(rng.randint(b, b * 12)):
            r = rng.randint(1, min(3, b))
            neg = [-rng.choice(t) for t in rng.sample(triples, r)]
            pos = rng.sample(labels, 3 - r if rng.randrange(3) else rng.randrange(4 - r))
            rows.append(tuple(neg + pos))
        if rng.randrange(3) == 0:
            rows.extend([rng.choice(rows), (-labels[0], -labels[0], labels[-1])])
        rng.shuffle(rows)
        yield n, rows, True


def run(policy, count, seed):
    require(verify(policy, "minones")["depth"] is None, "expected the complete trial search")
    rng, stats, cache = Random(seed), Counter(), {}
    solver = Solver(policy, audit=True)
    q = rational(policy["point"]["k"])
    for n, rows, solve in cases(rng, count):
        if n not in cache:
            cache[n] = masks(n)
        literals, full, population = cache[n]
        before = full
        for c in rows:
            good = 0
            for v in c:
                good |= literals[v]
            before &= good
        f = convert("minones", rows)
        kind, out = alternatives(policy, f, stats=stats)
        stats[kind] += 1
        stats["formulas"] += 1
        stats["assignments"] += 1 << n
        best = next((k for k, mask in enumerate(population) if before & mask), None)
        if kind == "satisfied":
            selected = sum(1 << (x - 1) for x in set(out))
            require(best == len(out) and (before >> selected) & 1, f"invalid trial {rows}")
        else:
            require(kind == "conflicts", f"unexpected case {kind}")
            arms = Counter()
            covered = 0
            for pins in out:
                require(len(set(map(abs, pins))) == len(pins), f"double pin {pins}")
                mask = full
                for x in pins:
                    mask &= literals[x]
                covered |= mask
                arms[sum(v > 0 for v in pins)] += 1
            require(before & ~covered == 0, f"lost assignment {rows}")
            require(arms == out.counts and not arms[0] and out.price(q) <= 1, f"wrong price {rows}")
            stats["arms"] += sum(arms.values())
        if solve:
            got = solver.solve(f)
            require((got and got["ones"]) == best, f"wrong optimum {rows}")
            if best:
                require(solver.solve(f, best - 1) is None, f"invalid budget {rows}")
            stats["solved"] += 1
    print(json.dumps(dict(seed=seed, **stats)))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("policy")
    cli.add_argument("--count", type=int, default=2000)
    cli.add_argument("--seed", type=int, default=681)
    a = cli.parse_args()
    run(read(a.policy), a.count, a.seed)
