"""Independent finite checks for the two-port compiler and iterative matching.

Run all 3^9 bipartite weightings, 2^10 small general graphs, and all
3^6 orientations of a six-variable terminal through the actual solver.
"""

import json
import sys
import time
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from vcsp.core import convert, read, require
from vcsp.edge import bipartite, dual, maximum, terminal
from vcsp.runtime import Solver
from verifier.vcsp.edge import check_dual


def optimum(graph):
    """Vertex-subset dynamic program independent of the two-port code."""
    neighbours = {}
    for (a, b), w in graph.items():
        neighbours.setdefault(a, []).append((b, w))
        neighbours.setdefault(b, []).append((a, w))

    @lru_cache(None)
    def visit(remaining):
        if not remaining:
            return 0
        x = min(remaining)
        rest = remaining - {x}
        return max([visit(rest)] + [w + visit(rest - {y}) for y, w in neighbours[x] if y in rest])

    return visit(frozenset(neighbours))


def split_graphs(values, stats):
    left = set(range(3))
    for weights in product(values, repeat=9):
        graph = {e: w for e, w in zip(product(sorted(left), range(3, 6)), weights) if w}
        active = left.intersection(x for e in graph for x in e)
        chosen = bipartite(graph, active)
        prices = dual(graph, active, chosen)
        check_dual(graph, chosen, prices)
        require(sum(prices.values()) == optimum(graph), "bipartite optimum mismatch")
        stats["bipartite"] += 1


def graphs(count, seed, stats):
    rng = Random(seed)
    options = terminal()

    def test(graph):
        selected = maximum(graph, options, stats, True)
        require(sum(graph[e] for e in selected) == optimum(graph), "general matching mismatch")
        stats["graphs"] += 1

    for keep in product(range(2), repeat=10):
        test({e: rng.randint(1, 99) for e, ok in zip(combinations(range(5), 2), keep) if ok})
    for i in range(count):
        size = rng.randint(6, 10)
        test(
            {e: rng.randint(1, 10) for e in combinations(range(size), 2) if rng.random() < 0.1 + (i % 6) / 10}
        )


def instance(kinds):
    slots = [[] for v in range(4)]
    units = []
    for i, ((a, b), kind) in enumerate(zip(combinations(range(4), 2), kinds, strict=True), 1):
        slots[a].append(i)
        slots[b].append(i if kind == 0 else -i)
        units.append(([-i if kind != 1 else i], 90 + i if kind == 0 else 1 + i))
    return convert("weighted", units + [(s, 80 - i) for i, s in enumerate(slots)])


def formulas(policy, stats):
    solver = Solver(policy, audit=True)
    for kinds in product(range(3), repeat=6):
        f = instance(kinds)
        answer = solver.solve(f)
        rows = f.native()[1]
        expected = min(
            sum(w for c, w in rows if all(bool(bits >> (abs(x) - 1) & 1) != (x > 0) for x in c))
            for bits in range(64)
        )
        require(answer["penalty"] == expected == f.value(set(answer["true"])), "wrong two-port solution")
        stats.update(solver.stats)
        stats["formulas"] += 1
        stats["assignments"] += 64
        stats["mixed"] += int(len(set(kinds)) > 1)
    require(stats["terminal"] >= stats["formulas"], "missing terminal visits")


def main():
    parser = ArgumentParser()
    parser.add_argument("policy", type=Path)
    parser.add_argument("--count", type=int, default=300)
    parser.add_argument("--seed", type=int, default=294)
    args = parser.parse_args()
    start = time.monotonic()
    stats = Counter()
    split_graphs((0, 1, 2), stats)
    graphs(args.count, args.seed, stats)
    formulas(read(args.policy), stats)
    print(json.dumps(dict(seed=args.seed, seconds=round(time.monotonic() - start, 3), **stats)))


if __name__ == "__main__":
    main()
