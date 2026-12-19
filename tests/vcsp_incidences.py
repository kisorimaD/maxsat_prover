"""Exercise all pivot choices on sparse parents, including actions not chosen.

An individual abstract row must dominate the concrete effect *throughout*
the admissible cone of feature prices. Testing one optimized point alone
can miss a bad sign, a double charge or an incorrect observation.
"""

import json
import sys
import time
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from vcsp.core import convert, read, require
from vcsp.discover import adjacent_layers
from vcsp.interfaces import match_projection
from vcsp.measure import delta
from vcsp.pattern import window_key
from vcsp.stars import context, star
from vcsp.weighted import clean, incidence, observe, project_literal
from verifier.vcsp.bounds import classes, possibilities
from verifier.vcsp.dispatch import verify

CLASSES = classes(8)
AXES = ("m", "degree3", "low_units", "degree4")


def coordinates(row):
    # Write a=-log(A), b=-log(B), u=-log(U). The nonnegative
    # coordinates are log(q)-2a-2u, a-2b, u, b.
    m, t, u, k = row
    return m, 2 * m - t, 2 * m - u, 4 * m - 2 * t - k


@lru_cache(maxsize=6000)
def candidates(key, plus, forced, ctx, projection, contact, windows, horizon):
    cap, all_units, covered, marked, unpriced = ctx
    scenarios = possibilities(
        key,
        CLASSES[key],
        plus,
        forced,
        cap,
        all_units,
        covered,
        "low_units",
        projection,
        None,
        True,
        contact,
        marked,
        unpriced,
        windows,
        horizon,
    )
    return tuple(map(coordinates, scenarios))


def generate(rng, n, cap, style):
    # A cycle makes the incidence map injective. Additional groups
    # usually intersect in one position, but also test higher overlaps.
    vertices = list(range(1, n + 1))
    rows = [[v, vertices[(i + 1) % n]] for i, v in enumerate(vertices)]
    unit = set()
    target = {}
    pairs = {tuple(sorted(r)) for r in rows}
    for v in vertices:
        degree = cap if style == 0 or rng.random() < 0.58 else rng.randint(3, cap)
        target[v] = degree
        if style in (1, 2) and degree == cap or style == 3 or rng.random() < 0.23:
            rows.append([v])
            unit.add(v)
    for k in range(3, cap + 1):
        active = [v for v in vertices if target[v] >= k + int(v in unit)]
        rng.shuffle(active)
        while active:
            block = [active.pop()]
            size = rng.choice((2, 2, 2, 3, 3, 6))
            for v in active.copy():
                if len(block) >= size:
                    break
                if style == 4 or all(tuple(sorted((v, x))) not in pairs for x in block):
                    block.append(v)
                    active.remove(v)
            if len(block) == 1 and block[0] in unit:
                continue
            rows.append(block)
            pairs.update(tuple(sorted(p)) for p in combinations(block, 2))
    for v in vertices:
        slots = [i for i, row in enumerate(rows) if v in row]
        unary = [i for i in slots if len(rows[i]) == 1]
        if unary and style == 2 and target[v] == cap:
            negative = unary
        else:
            negative = rng.sample(slots, rng.randrange(1, len(slots)))
        for i in negative:
            rows[i][rows[i].index(v)] = -v
    return convert("weighted", [(row, rng.choice((1, 1, 1, 3, 7, 9, 10**18))) for row in rows])


def probe(f, occ, x, key, cap):
    """Yield the joint observations that may be used for this pivot."""
    yield None
    if sum(key[:2]) != cap or cap > 5:
        return
    binary = {}
    for direction, size in zip((1, -1), key[3:], strict=True):
        if not size:
            continue
        binary[direction] = observe(f, occ, direction * x)
        yield direction, binary[direction]
        if cap == 3:
            for i in occ[direction * x]:
                row = f.factors[i].args
                if len(row) != 2:
                    continue
                y = next(v for v in row if v != direction * x)
                other = 1 if len(occ[y]) == 2 else -1
                has_unit = any(len(f.factors[j].args) == 1 for j in occ[y] + occ[-y])
                more = observe(f, occ, -direction * x) == "unit"
                yield direction, other, has_unit, more
    if len(binary) == 2 and cap < 5:
        yield 0, binary[1] + "/" + binary[-1]
    if cap == 4 and len(occ[-x]) == 1:
        row = f.factors[occ[-x][0]].args
        if len(row) >= 3:
            yield "port", "port" + str(max(len(occ[y]) + len(occ[-y]) for y in row if y != -x))


def inspect(f, policy, stats):
    occ = incidence(f)
    small = [v for v in f.variables if len(occ[v]) + len(occ[-v]) <= 4]
    if any(len(set(occ[x] + occ[-x] + occ[y] + occ[-y])) <= 4 for x, y in combinations(small, 2)):
        return
    if next(adjacent_layers(f), None) is not None:
        return
    project = all(project_literal(f, occ, rule) is None for rule in policy["projection"])
    config = policy["tree"]["interfaces"]
    guards = []
    for test in config["tests"]:
        spec = test["window"]
        if match_projection(f, config["table"], spec) is None:
            guards.append(window_key(spec))
    windows = tuple(guards)
    index = {}
    for v in sorted(f.variables):
        x = v if len(occ[v]) >= len(occ[-v]) else -v
        index[x] = star(*[[len(f.factors[i].args) for i in occ[y]] for y in (x, -x)], limit=8)
    ctx = context(index.values(), True)
    stats["parents"] += 1
    stats["cap-" + str(ctx[0])] += 1
    stats["unpriced"] += int(ctx[4])
    for x, key in index.items():
        stats["stars"] += 1
        moves = [(x,), (-x,)]
        if len(occ[-x]) == 1 and CLASSES[key] is not None:
            moves.extend((-x, -y) for y in f.factors[occ[-x][0]].args if y != -x)
        observations = list(probe(f, occ, x, key, ctx[0]))
        for pins in moves:
            child, _ = clean(f.restrict(pins))
            row = delta(f, child, AXES)
            observed = coordinates(tuple(row[k] for k in AXES))
            stats["calls"] += 1
            if len(pins) == 2:
                stats["forced"] += 1
            for contact in observations:
                if contact and contact[0] == "port" and len(pins) == 2:
                    if int(contact[1][-1]) != len(occ[pins[1]]) + len(occ[-pins[1]]):
                        continue
                rows = candidates(
                    key,
                    pins[0] == x,
                    len(pins) > 1,
                    ctx,
                    project,
                    contact,
                    windows,
                    policy["tree"]["horizon"],
                )
                if not any(all(a <= b for a, b in zip(observed, r, strict=True)) for r in rows):
                    print(
                        json.dumps(
                            dict(
                                parent=f.data(),
                                child=child.data(),
                                star=key,
                                ctx=ctx,
                                project=project,
                                pins=pins,
                                contact=contact,
                                windows=windows,
                                delta=row,
                            )
                        ),
                        file=sys.stderr,
                    )
                    raise ValueError("the concrete effect is outside all verified cones")
                stats["comparisons"] += 1


def run(policy, count, seed):
    require(verify(policy, "weighted")["enabled_pairs"] == 99, "expected an extended policy")
    start = time.monotonic()
    stats = Counter()
    rng = Random(seed)
    for i in range(count):
        cap = rng.choice((3, 3, 3, 4, 4, 4, 4, 5, 5, 6, 8, 11))
        raw = generate(rng, rng.randint(6, 14), cap, rng.randrange(5))
        f, _ = clean(raw)
        if f.factors:
            inspect(f, policy, stats)
    require(stats["comparisons"] > count, "too few observable effects")
    print(json.dumps(dict(seed=seed, trials=count, stats=stats, seconds=time.monotonic() - start)))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("policy")
    cli.add_argument("--count", type=int, default=300)
    cli.add_argument("--seed", type=int, default=249)
    args = cli.parse_args()
    run(read(args.policy), args.count, args.seed)
