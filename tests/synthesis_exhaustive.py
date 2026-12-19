"""Execute four verified strategies on every input of the full unit-weight bench."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from synthesis.io import save
from synthesis.language import WEIGHTED, digest, normalize, read_json, require
from synthesis.replay import check
from synthesis.weighted import Solver


@lru_cache(None)
def truth_tables(n):
    """Build the truth table of each permitted clause by literal evaluation."""
    clauses = [tuple((i+1)*s for i, s in enumerate(pattern) if s)
               for pattern in product((-1, 0, 1), repeat=n) if 1 <= n-pattern.count(0) <= 3]
    scores = {c: tuple(any(bool(bits & (1 << (abs(x)-1))) == (x > 0) for x in c)
                       for bits in range(1 << n)) for c in clauses}
    return clauses, scores


def batches(n, m, start=0, prefix=()):
    """Partition combinations by a common prefix. Never quotient by signatures."""
    clauses, _ = truth_tables(n)
    if comb(len(clauses)-start, m-len(prefix)) <= 150000:
        yield n, m, start, prefix
    else:
        for index in range(start, len(clauses)-m+len(prefix)+1):
            yield from batches(n, m, index+1, prefix+(clauses[index],))


def initialize(strategies):
    global solvers
    solvers = {name: Solver(*data) for name, data in strategies.items()}


def evaluate(batch):
    n, m, start, prefix = batch
    clauses, scores = truth_tables(n)
    histogram = Counter()
    seen = 0
    for suffix in combinations(clauses[start:], m-len(prefix)):
        seen += 1
        sample = prefix+suffix
        occ = Counter(l for c in sample for l in c)
        if any(not occ[v] or not occ[-v] or occ[v]+occ[-v] < 3 for v in range(1, n+1)):
            continue
        sums = list(map(sum, zip(*(scores[c] for c in sample))))
        optimum = max(sums)
        histogram[m-optimum] += 1
        rows = tuple((c, 1) for c in sample)
        for name, solver in solvers.items():
            answer = solver.solve(rows)
            chosen = answer["true"]
            if chosen != sorted(set(chosen)) or any(not 1 <= v <= n for v in chosen):
                raise AssertionError((name, rows, "invalid witness", chosen))
            bits = sum(1 << (v-1) for v in chosen)
            if answer["reward"] != optimum or answer["penalty"] != m-optimum or sums[bits] != optimum:
                raise AssertionError((name, rows, optimum, answer))
    return f"{n}/{m}", seen, histogram


def experiment(tasks, certificates):
    """Reusing a batch requires the same solver, oracle, inputs and proof bytes."""
    sources = [Path(__file__).resolve(), *sorted((ROOT/"synthesis").glob("*.py"))]
    return digest(dict(batches=tasks, proofs=certificates, python=sys.version,
                       sources={str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in sources}))


def checkpoint(path, key, finished, elapsed):
    # Store only counts for completed batches. A killed worker never
    # causes a partially evaluated prefix to be skipped on resumption.
    state = dict(experiment=key, batches=finished, milliseconds=int(elapsed*1000))
    save(path, dict(state, sha256=digest(state)))


def restore(path, key, tasks):
    state = read_json(path.read_bytes())
    valid = state.pop("sha256", None) == digest(state)
    require(valid and state["experiment"] == key, "changed experiment or damaged checkpoint")
    for label, item in state["batches"].items():
        i = int(label)
        require(str(i) == label and 0 <= i < len(tasks), "unknown batch")
        n, m, start, prefix = tasks[i]
        seen, *counts = item
        require(len(counts) == m+1 and all(type(x) is int and x >= 0 for x in item)
                and seen == comb(len(truth_tables(n)[0])-start, m-len(prefix)) >= sum(counts),
                "inconsistent batch counts")
    return state["batches"], state["milliseconds"]/1000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--resume", action="store_true", help="reuse finished batches after an interruption")
    args = parser.parse_args()
    require(args.jobs > 0, "positive worker count required")
    start = time.monotonic()
    strategies, proofs, certificates = {}, {}, {}
    for folder, name in (("blind/root", "weighted-root"), ("blind/triples-fit", "weighted-triples"),
                         ("components", "weighted-components"),
                         ("finite-all", "finite-all")):
        print(f"Verifying {name}", flush=True)
        proof = (args.out/folder/"proof.jsonl").read_bytes()
        certificates[name] = sha256(proof).hexdigest()
        header, row, _ = proof.splitlines()
        cfg = read_json(header)["config"]
        source = normalize(read_json((ROOT/"experiments"/(name+".json")).read_bytes()))
        report = check(proof, WEIGHTED)
        require(report["status"] == "verified", f"unverified {name}")
        if name == "weighted-triples":
            require(report["full_synthesis"] and "triple_interval" in report and
                    Fraction(report["q"]) == Fraction("1.365676519989626"), "unfitted triple strategy")
            source.update(target=cfg["target"], domain=dict(source["domain"], discount=cfg["domain"]["discount"]))
        require(cfg == source, f"unexpected experiment for {name}")
        strategies[name] = cfg, read_json(row)["tree"]
        proofs[name] = report["tree_sha256"]
        if name == "finite-all":
            expected, inputs = report["normalization"], report["inputs"]
    tasks = [batch for n in range(2, 5) for m in range(1, 7) for batch in batches(n, m)]
    key = experiment(tasks, certificates)
    path = args.out/"exhaustive-progress.json"
    finished, earlier = restore(path, key, tasks) if args.resume else ({}, 0)
    resumed = len(finished)
    checked = last_save = time.monotonic()
    if not args.resume:
        checkpoint(path, key, finished, 0)
    total = sum(sum(item[1:]) for item in finished.values())
    if resumed:
        print(f"Restored {resumed} batches, {total}/{inputs} normalized inputs", flush=True)
    with ProcessPoolExecutor(args.jobs, initializer=initialize, initargs=(strategies,)) as pool:
        results = {pool.submit(evaluate, task): i for i, task in enumerate(tasks) if str(i) not in finished}
        for f in as_completed(results):
            i = results[f]
            label, seen, hist = f.result()
            n, m = tasks[i][:2]
            require(label == f"{n}/{m}", "wrong batch label")
            finished[str(i)] = [seen, *(hist[r] for r in range(m+1))]
            total += sum(hist.values())
            now = time.monotonic()
            if now-last_save >= 30 or len(finished) == len(tasks):
                checkpoint(path, key, finished, earlier+now-checked)
                last_save = now
                print(f"{len(finished)}/{len(tasks)} batches, {total}/{inputs} normalized inputs", flush=True)
    stats = {k: Counter() for k in expected}
    raw = Counter()
    for i, (n, m, *_rest) in enumerate(tasks):
        seen, *counts = finished[str(i)]
        raw[f"{n}/{m}"] += seen
        stats[f"{n}/{m}"].update({r: count for r, count in enumerate(counts) if count})
    for k, counts in expected.items():
        require(raw[k] == sum(counts.values()), f"wrong count before normalization for {k}")
        require(sum(stats[k].values()) == counts["kept"], f"wrong normalized count for {k}")
    require(total == inputs == 16268885, "incomplete differential test")
    save(args.out/"exhaustive-report.json", dict(
        trees=proofs, inputs_per_solver=total, enumerated=sum(raw.values()), penalties=stats,
        valuations=sum(counts["kept"] * 2**int(k.split("/")[0]) for k, counts in expected.items()),
        verification_seconds=checked-start, differential_seconds=earlier+time.monotonic()-checked,
        jobs=args.jobs, resumed_batches=resumed, experiment=key, certificates=certificates))
    path.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
