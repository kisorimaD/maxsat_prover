"""Long independent semantic checks on both raw and normalized inputs."""

import json
import sys
import time
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from vcsp.core import INF, convert, rational, read
from vcsp.runtime import Solver


def optimum(profile, rows, n):
    def mask(c):
        return sum(1 << (x - 1) for x in set(c) if x > 0)

    raw = [(r, 1) for r in rows] if profile == "minones" else rows
    terms = [(mask(c), mask([-v for v in c]), w) for c, w in raw]
    if profile == "minones":
        return min(
            (x.bit_count() for x in range(1 << n) if all((x & a) or (~x & b) for a, b, _ in terms)),
            default=INF,
        )
    return max(sum(w for a, b, w in terms if x & a or ~x & b) for x in range(1 << n))


def exercise(policy, count, seed):
    s = Solver(policy, audit=True)
    stats = Counter()
    profile = policy["profile"]
    rng = Random(seed)
    start = time.monotonic()
    for trial in range(count):
        n = rng.randint(1, 9)
        rows = []
        for i in range(rng.randint(0, min(30, 3 * n + 5))):
            cap = 3 if profile == "minones" else n
            size = rng.randint(0, cap) if trial % 4 == 0 else rng.randint(1, min(n, 3, cap))
            xs = rng.choices(range(1, n + 1), k=size) if trial % 4 == 0 else rng.sample(range(1, n + 1), size)
            body = tuple(x * rng.choice((-1, 1)) for x in xs)
            weight = 1 if trial % 3 == 0 else rng.randint(1, 127)
            if profile == "signed" and rng.randrange(2):
                if policy.get("ratio"):
                    weight += int(rational(policy["ratio"]) * 127)
                weight *= -1
            rows.append(body if profile == "minones" else (body, weight))
        try:
            expected = optimum(profile, rows, n)
            f = convert(profile, rows)
            got = s.solve(f)
            stats.update(s.stats)
            if profile == "minones":
                actual = INF if got is None else len(got["true"])
                if 0 < actual < INF:
                    assert s.solve(f, actual - 1) is None
            else:
                actual = got["reward"]
            assert actual == expected, (got, expected)
        except Exception:
            print("trial", trial, "seed", seed, "input", rows, file=sys.stderr)
            raise
    print(
        json.dumps(
            dict(
                profile=profile,
                checked=count,
                seed=seed,
                totals=stats,
                seconds=round(time.monotonic() - start, 3),
            )
        )
    )


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("policy", nargs="+")
    cli.add_argument("--count", type=int, default=3000)
    cli.add_argument("--seed", type=int, default=247)
    args = cli.parse_args()
    for path in args.policy:
        exercise(read(path), args.count, args.seed)
