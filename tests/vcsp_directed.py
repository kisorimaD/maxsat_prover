"""Directed exercise of every observable star and long cleanup segments."""

import json
import sys
import time
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tests.vcsp_stress import optimum
from vcsp.core import convert, read, require
from vcsp.facts import derive
from vcsp.measure import delta, ratio
from vcsp.optimize import point_of
from vcsp.pairs import decode
from vcsp.runtime import Solver
from vcsp.stars import alphabet, context
from vcsp.weighted import classify, clean, incidence, pair, project_literal
from verifier.vcsp.bounds import classes, possibilities
from verifier.vcsp.steps import check_flow


def make_star(key, ray, extra=0):
    p, n, u, b, c = key
    lengths = []
    for sign, size, binary in ((1, p, b), (-1, n, c)):
        lengths += [(sign, 1)] * (u == sign)
        lengths += [(sign, 2)] * binary
        lengths += [(sign, 3)] * (size - binary - (u == sign))
    if p + n == ray:
        lengths.extend([(1, 2)] * extra)
    count = max(5, sum(w - 1 for _, w in lengths))
    vertices = list(range(2, 2 + count))
    ports = iter(vertices)
    clauses = [(s, *(next(ports) for _ in range(w - 1))) for s, w in lengths]
    # The independent directed ring contributes two occurrences of each
    # polarity, an injection and no additional occurrences of the pivot.
    for i, v in enumerate(vertices):
        clauses.extend([(-v, vertices[(i + 1) % count]), (-v, vertices[(i + 2) % count])])
    return convert("weighted", [(row, 2 * i + 1) for i, row in enumerate(clauses)])


def graph_instance(n, rng):
    gates = [[] for _ in range(n)]
    units = []
    for i, (a, b) in enumerate(combinations(range(n), 2), 1):
        x = i * rng.choice([-1, 1])
        gates[a].append(x)
        gates[b].append(x)
        units.append(([-x], rng.randint(1, 10)))
    return convert("weighted", units + [(h, rng.randint(5, 23)) for h in gates])


def dirty_pairs(policy, stats):
    """Realize every canonical pair with one private tail per slot.

    The other names have signed neighbours and distinct positions in a
    separate directed ring. No preliminary reduction can decide them.
    """
    scope = policy["tree"].get("routes")
    if scope is None:
        return
    from vcsp.embedding import instantiate, restore
    from vcsp.weighted import undo

    for key in policy["pairs"]["rules"]:
        rows = [decode(h) + [i] for i, h in enumerate(key.split(), 3)]
        n = max(5, len(rows))
        rows += [[-x - 3, (x + d) % n + 3] for d in (1, 2) for x in range(n)]
        f = convert("weighted", [(row, i + 1) for i, row in enumerate(rows)])
        require(not clean(f)[1], "the pair was not isolated")
        hit = pair(f, incidence(f), policy["pairs"], scope)
        stats["pair-shapes"] += 1
        require((hit is not None) == (key in scope), f"wrong match for {key}")
        if not hit:
            continue
        p, a, binding = hit
        child, frames = clean(instantiate(f, p, a, binding), audit=True)
        price = ratio(delta(f, child, policy["point"]), policy["point"])
        require(price <= 1, f"overpriced projection {key}")
        # Compare with an independent, raw-clause enumeration including
        # the surrounding ring, then lift using only the actual binding.
        value, assignment = child.optimum()
        answer = restore(f, p, a, binding, undo(frames, assignment))
        reference = optimum("weighted", f.native()[1], max(f.variables))
        require(f.value(answer) == value == f.ceiling - reference, f"projection changed optimum at {key}")
        stats["dirty-folds"] += 1


def regular(n, degree, rng):
    """Start with two directed contacts; group remaining incidences."""
    v = list(range(1, n + 1))
    rows = [[x, v[(i + 1) % n]] for i, x in enumerate(v)]
    for _ in range(degree - 2):
        rng.shuffle(v)
        end = 0
        while end < n:
            width = rng.choice((1, 2, 2, 3, 5))
            rows.append(v[end : end + width])
            end += width
    for x in v:
        ids = [i for i, r in enumerate(rows) if x in r]
        count = rng.randint(1, degree - 1)
        for i in rng.sample(ids, count):
            rows[i][rows[i].index(x)] = -x
    return convert("weighted", [(r, rng.randint(1, 100)) for r in rows])


def star_check(policy, stats):
    limit = 8 if "degree4" in policy["point"] else 7
    domain = classes(limit)
    point = point_of(policy)
    extended = len(point) == 4
    from verifier.vcsp.interfaces import conditions

    windows = conditions(policy["tree"]["interfaces"]) if extended else ()
    (unit,) = set(policy["point"]) - {"m", "degree3", "degree4"}
    require(set(domain) == set(alphabet(limit)), "different finite languages")
    for key in sorted(domain):
        f = make_star(key, limit, extra=5 if key[0] + key[1] == limit else 0)
        require(not clean(f)[1], "the directed parent is not reduced")
        occ = incidence(f)
        require(pair(f, occ, policy["pairs"]) is None, "unexpected pair")
        rules = policy["projection"] if extended else [policy["projection"]]
        for rule in rules or []:
            require(project_literal(f, occ, rule) is None, "unexpected head shortening")
        index = classify(f, occ, limit)
        require(index[key] == 1, "failed to realize signature")
        stats["stars"] += 1
        ctx = context(index, extended)
        choices = [[1], [-1]]
        if key[1] == 1 and key[2] != -1 and domain[key] is not None:
            port = f.factors[occ[-1][0]].args[1]
            choices.append([-1, -port])
        for pins in choices:
            g = f.restrict(pins)
            child, frames = clean(g, audit=True)
            steps = [move for _, move in frames]
            fact, why = derive(f, pins, steps, ["variable", 1, None])
            require(fact is not None and fact["rate"] <= 1, f"unaccounted cleanup {key} {why}")
            states = [f, g] + [state for state, _ in frames[1:]]
            if frames:
                states.append(child)
            check_flow(states, pins, steps, fact)
            possibilities_here = possibilities(
                key,
                domain[key],
                pins[0] > 0,
                len(pins) > 1,
                *ctx[:3],
                unit,
                bool(policy["projection"]),
                None,
                extended,
                marked=extended and ctx[3],
                unpriced=extended and ctx[4],
                windows=windows,
                horizon=policy["tree"].get("horizon", 9),
            )
            upper = max(product_of(point, v) for v in possibilities_here)
            actual = ratio(delta(f, child, policy["point"]), policy["point"])
            require(actual <= upper, f"underpriced {key} {pins} {actual} > {upper}")
            stats["arms"] += 1
            stats["cleanup"] += len(steps)


def product_of(point, v):
    result = 1
    for base, power in zip(point, v, strict=True):
        result *= base**power
    return result


def stress(policy, count, seed):
    rng = Random(seed)
    stats = Counter()
    start = time.monotonic()
    solver = Solver(policy, audit=True)
    star_check(policy, stats)
    dirty_pairs(policy, stats)
    for i in range(count):
        if i % 23 == 0:
            f = graph_instance(rng.choice((4, 5)), rng)
        else:
            f = regular(rng.randint(4, 10), rng.choice((3, 3, 4, 4, 5, 6)), rng)
        reference = optimum("weighted", f.native()[1], max(f.variables))
        try:
            answer = solver.solve(f)
            require(answer["reward"] == reference, "wrong lifted optimum")
        except Exception:
            print("trial", i, "seed", seed, "data", f.data(), file=sys.stderr)
            raise
        stats.update(solver.stats)
    print(json.dumps(dict(seed=seed, formulas=count, stats=stats, seconds=time.monotonic() - start)))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("policy")
    cli.add_argument("--count", type=int, default=1000)
    cli.add_argument("--seed", type=int, default=249)
    args = cli.parse_args()
    stress(read(args.policy), args.count, args.seed)
