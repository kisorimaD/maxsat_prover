"""Recompute marked Priority cases from concrete inputs, including both signed arms."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import chain, product
from pathlib import Path
from random import Random
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from priority.solve import mass, measure_features
from synthesis.io import save
from synthesis.language import WEIGHTED, normalize, read_json, require
from synthesis.priority import Solver, cost, monomial, scenario
from synthesis.replay import check
from marked_examples import collision, directed, five_slots, separated
from synthesis_stress import matched_case, samples
from test_synthesis import oracle
from verifier.v3.priority import features


def degrees(f):
    return Counter(abs(v) for c, _ in f for v in c)


def counted(rows):
    degree = degrees(rows)
    freq = Counter(v for c, _ in rows for v in c)
    return {c[0] for c, _ in rows if len(c) == 1 and (degree[abs(c[0])] == 3 or
            (degree[abs(c[0])] == 4 and freq[c[0]] > 1))}


def identify(parent, children, observation, changes, cases):
    """Select a joint case by signs, widths and actual losses, without prices."""
    x, = observation["assignments"][0]
    f = observation["action"]
    pos, neg = ([len(c) for c, _ in parent if lit in c] for lit in (x, -x))
    m, n = (min(9, -e[0]) for e in changes)
    binary = pos.count(2)
    unit = int(1 in pos or 1 in neg)
    if f == "large" and len(neg) == 1:
        f = "large-unit" if neg == [1] else "large-rare"
    if f == "cubic-branch" and unit:
        f = "cubic-unit"
    reverse = False
    if f in ("regular-22", "regular-contact", "balanced-contact", "cubic-unit") and n > m:
        m, n = n, m
        reverse = True
    key, label = f"{f}/{m}/{n}", None
    if (f == "cubic-branch" and (m, n) == (4, 3) or
            f == "singleton-branch" and (m, n) == (6, 1)):
        key, match = matched_case(parent, children, observation, cases)
        return key, match["powers"]
    if f in ("five-singleton", "singleton-branch") and (m, n) == (5, 1):
        key += f"/binary={binary}"
        t = pos.count(3)
        match, = [s for s in cases[key] if s["ternaries"] == t]
        return key+f"/ternary={t}", match["powers"]
    if f == "five-32" and (m, n) == (3, 2):
        label = "widths="+",".join("".join(str(min(w, 4)) for w in sorted(side)) for side in (pos, neg))
    elif f in ("large-unit", "five-singleton") and (m, n) == (6, 1):
        lost = set(degrees(parent))-set(degrees(children[0][1]))-{abs(x)}
        long = sum(w >= 3 for w in pos)
        label = "at-most-one" if len(lost) <= 1 else ("two-long" if long == 2 else "many-long")
    elif f == "regular-22" and (m, n) == (2, 2):
        if binary > neg.count(2):
            pos, neg, reverse = neg, pos, True
        key += "/binary="+str([pos.count(2), neg.count(2)])
        label = f"ternaries={pos.count(3)},{neg.count(3)}"
    elif n == 2 and (f in ("regular-22", "regular-contact") or f == "balanced-contact" and m >= 4):
        key += f"/unit={unit}"
    elif f in ("mixed-balanced", "balanced-contact", "regular-22", "regular-contact") and min(m, n) >= 3:
        if f in ("mixed-balanced", "balanced-contact") and (m, n) == (3, 3):
            key += f"/unit={unit}"
            if unit:
                reverse = 1 in pos
                label = "empty-unit-side-first"
            elif f == "mixed-balanced":
                label = "triple-remains"
        else:
            label = "nonunit-on-each-side"
    elif f == "mixed-balanced" and (m, n) == (3, 2):
        before, after = degrees(parent), degrees(children[0][1])
        moves = sum(before[v]-after[v] for v in after)
        key += f"/other={min(moves, 2)}"
        if moves >= 2:
            label = "binary" if binary else ("both-ternary" if max(pos) == 3 else "wide")
    elif f == "mixed-balanced" and n == 2 and m >= 4:
        if m == 4:
            key += f"/unit={unit}"
        label = "binary" if binary else "no-binary"
    elif f == "four-rare":
        if (m, n) == (3, 2):
            key += f"/binary={int(bool(binary))}"
            if binary:
                label = "all-binary" if binary == 3 else "long"
        elif (m, n) == (3, 3):
            label = "unit" if unit else "no-unit"
        elif (m, n) == (4, 2):
            units = counted(children[1][1])-counted(parent)
            label = "new-unit" if units else "extra-transition"
        elif m >= 5 and n == 2:
            key += "/last="+str(int(changes[1][3] < 0))
            if m == 5:
                _, forced = observation["assignments"][1]
                fixed = {abs(x), abs(forced)}
                external = {abs(v) for c, _ in parent if -x in c or forced in c for v in c}-fixed
                label = "isolated-triple" if not external and degrees(parent)[abs(forced)] == 3 else "four-or-survivor"
    elif f == "cubic-branch" and n == 2 and m in (6, 7):
        label = "binary" if binary else "no-binary"
    elif f == "singleton-branch" and n == 1 and m >= 7:
        if binary:
            label = "binary"
        elif m >= 9:
            label = "no-binary"
        elif max(pos) == 3:
            label = "three-ternaries"
        else:
            degree = degrees(parent)
            gone = degree.keys()-degrees(children[0][1]).keys()-{abs(x)}
            triples = sum(degree[v] == 3 for v in gone)
            fours = len(gone)-triples
            # The relaxed tail may fill unused slots with phantom
            # disappearances. Keep the actual number of triples.
            label = next(s["part"] for s in cases[key] if s["part"].startswith(f"wide/lost={triples},")
                         and int(s["part"].split(",")[-1]) >= fours)
    match, = [s for s in cases[key] if s.get("part") == label]
    return key+("/"+label if label else ""), match["powers"][::-1] if reverse else match["powers"]


def run(folder, count, seed):
    data = (folder/"priority-marked/proof.jsonl").read_bytes()
    header, row, _ = data.splitlines()
    cfg = normalize(read_json((ROOT/"experiments/priority-marked.json").read_bytes()))
    require(read_json(header)["config"] == cfg, "unexpected marked experiment")
    report = check(data, WEIGHTED)
    require(report["status"] == "conditional" and report["short_scenarios"] == 827, "missing marked proof")
    tree = read_json(row)["tree"]
    cases = {r["id"]: r["scenarios"] for r in tree["short"]["branches"]}
    maximum = Fraction(report["short_maximum"])
    rules, hits, buckets = Counter(), Counter(), Counter()
    oracles, total = Counter(), 0
    start = time.monotonic()
    targets = list(directed())
    forced = (five_slots(widths) for widths in product((2, 3, 4), repeat=5))
    additional = [five_slots([2]*5, k) for k in (1, 2, 3)]+[collision(True), collision(False)]
    with Solver(dict(tree, extension=dict(kind="fallback"))) as baseline, Solver(tree) as extended:
        bases = baseline.bases
        batches = [("directed", targets), ("widths", ((None, raw) for raw in chain(forced, additional))),
                   ("random", ((None, raw) for raw in samples(count, Random(seed)))),
                   ("separated", ((None, raw) for raw in separated(count, Random(seed+1))))]
        inputs = ((batch, target, raw) for batch, items in batches for target, raw in items)
        for i, (batch, target, raw) in enumerate(inputs):
            _, parent = baseline.clean(raw)
            vector = measure_features(parent, bases)
            require(list(vector) == features(parent, 8), "wrong parent marks")
            buckets[vector[-1]] += 1
            total += 1
            for solver in (baseline, extended):
                info = {}
                name, calls = solver.step(parent, observation=info)
                rules[name] += 1
                if solver is baseline and target:
                    require(name == "guard" if target == "guard" else len(calls) == 2 and name != "split",
                            f"did not exercise {target}")
                if not calls:
                    continue
                changes = scenario(parent, calls, bases)
                parent_mass = mass(parent, bases)
                pieces = [mass(g, bases)/parent_mass for _, g in calls]
                require(sum(pieces) == cost(bases, changes), f"cost mismatch {seed}/{i}/{name}")
                for (_, g), effect in zip(calls, changes):
                    require([x+y for x, y in zip(vector, effect)] == features(g, 8), "wrong child marks")
                    require(effect[0] < 0 or name == "guard" and effect[0] == 0 and
                            sum(len(c) for c, _ in g) < sum(len(c) for c, _ in parent), "nondecreasing rank")
                ratio = max(pieces) if name == "split" else sum(pieces)
                require(ratio <= 1, f"mass increase {seed}/{i}/{name}")
                if solver is not baseline:
                    continue
                extra = int(name.startswith(("pair", "one-port")))
                require(all(e[6] >= e[0]-extra for e in changes), f"width loss {seed}/{i}/{name}")
                if name == "guard" and changes[0][0] == 0:
                    require(changes[0][7] >= -1, "two marks lost at a guard")
                if len(calls) != 2 or name == "split":
                    continue
                require(ratio <= maximum, f"marked envelope violation {seed}/{i}/{name}")
                key, powers = identify(parent, calls, info, changes, cases)
                if target:
                    require(key == target, f"wrong scenario at {target}")
                hits[key] += 1
                for j, p in enumerate(powers):
                    require(pieces[j] <= monomial(bases, tuple(p)), f"bad joint bound {seed}/{i}/{key}/{j}")
            if target or batch in ("random", "separated") and oracles[batch] < 200 and len(degrees(raw)) <= 9:
                expected = sum(w for _, w in raw)-oracle(raw)
                require(baseline.optimum(raw) == extended.assignment(raw)[0] == expected, f"optimum {seed}/{i}")
                oracles[batch] += 1
            if (i+1) % 3000 == 0:
                print(f"{i+1} inputs, {len(hits)} cases, {sum(hits.values())} checked arm pairs", flush=True)
    require(all(buckets[k] for k in range(3)) and sum(k.startswith("five-32/3/2/") for k in hits) == 60,
            "incomplete marked width coverage")
    if seed == 17072 and count >= 24000:
        require(oracles["random"] == oracles["separated"] == 200 and
                {k.split("/")[0] for k in hits} == {k.split("/")[0] for k in cases}, "poor coverage")
    save(folder/"stress-marked.json", dict(seed=seed, cases=total, oracles=sum(oracles.values()),
         oracle_samples=oracles, rules=rules,
         directed=Counter(name for name, _ in targets),
         marked=buckets, refined=hits, tree_sha256=report["tree_sha256"], seconds=time.monotonic()-start))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis")
    parser.add_argument("--cases", type=int, default=24000)
    parser.add_argument("--seed", type=int, default=17072)
    args = parser.parse_args()
    require(args.cases > 0, "positive sample count required")
    run(args.out, args.cases, args.seed)
