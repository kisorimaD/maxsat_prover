"""Independently count weighted multisets and execute all small ones."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from synthesis.io import save
from synthesis.language import WEIGHTED, normalize, read_json, require
from synthesis.replay import check
from synthesis.weighted import Solver
from synthesis_exhaustive import truth_tables
from test_synthesis import finite_instances


def counted(n, width, colors, limit):
    """Unbounded knapsack over individual (body, weight) pairs.

    At each variable two counts saturated at 2 determine all normalization
    exclusions. Adding one type in ascending length order admits any number
    of copies, without multinomial coefficients or explicit multisets.
    """
    dp = [Counter() for _ in range(limit+1)]
    dp[0][(0,)*(2*n)] = 1
    bodies = 0
    for signs in product((-1, 0, 1), repeat=n):
        if not 1 <= n-signs.count(0) <= width:
            continue
        bodies += 1
        lanes = [2*i+(s < 0) for i, s in enumerate(signs) if s]
        table = {}
        for _ in range(colors):
            for m in range(1, limit+1):
                for key, count in dp[m-1].items():
                    if key not in table:
                        after = list(key)
                        for i in lanes:
                            after[i] = min(2, after[i]+1)
                        table[key] = tuple(after)
                    dp[m][table[key]] += count
    for m in range(1, limit+1):
        counters = dict(unused=0, pure=0, resolve11=0, kept=0)
        for key, count in dp[m].items():
            degrees = [a+b for a, b in zip(key[::2], key[1::2])]
            reason = "unused" if 0 in degrees else "pure" if 0 in key else "resolve11" if 2 in degrees else "kept"
            counters[reason] += count
        require(sum(counters.values()) == comb(colors*bodies+m-1, m), "wrong number of weighted multisets")
        yield m, counters


def census(domain):
    require(domain["repeats"] and "signature" not in domain, "expected the full repeated domain")
    return {f"{n}/{m}": counts for n in domain["variables"]
            for m, counts in counted(n, domain["width"], len(domain["weights"]), max(domain["clauses"]))
            if m in domain["clauses"]}


def experiment(out, name, reuse):
    general = {"root": "weighted-root", "triples-fit": "weighted-triples"}
    source = ROOT/"experiments"/(general.get(name, name)+".json")
    cfg = normalize(read_json(source.read_bytes()))
    folder = out/name
    generate = not reuse and name not in general
    if generate:
        subprocess.run([sys.executable, "-E", "-S", "-m", "search.synthesize",
                        "--config", source, "--out", folder], check=True, cwd=ROOT)
    proof = (folder/"proof.jsonl").read_bytes()
    header, row, _ = proof.splitlines()
    if generate:
        # The publishing process ran the independent verifier on this snapshot.
        report = json.loads((folder/"report.json").read_bytes())
        require(sha256(proof).hexdigest() == report["candidate_sha256"] and
                report["optimization"] == "optimal-on-declared-bench", "unfinished optimization")
    else:
        report = check(proof, WEIGHTED)
    actual = read_json(header)["config"]
    if name == "triples-fit":
        require("triple_interval" in report and Fraction(report["q"]) == Fraction("1.365676519989626"),
                "expected the fitted strategy")
        cfg.update(target=actual["target"], domain=dict(cfg["domain"], discount=actual["domain"]["discount"]))
    require(cfg == actual and report["status"] == "verified", f"wrong certificate for {name}")
    result = {k: report[k] for k in ("scope", "tree_sha256", "q", "maximum", "nodes", "inspections")}
    result["certificate"] = sha256(proof).hexdigest()
    if name not in general:
        counts = census(cfg["domain"])
        kept = sum(v["kept"] for v in counts.values())
        require(counts == report["normalization"] and kept == report["inputs"], "inconsistent multiset counts")
        result.update(normalization=counts, inputs=kept, raw=sum(sum(v.values()) for v in counts.values()),
                      bound=report["bench_lower_bound"])
    return Solver(cfg, read_json(row)["tree"]), result


def differential(n, m, weights, solvers):
    """Run *each* weighting independently, including mixed and identical copies."""
    _, tables = truth_tables(n)
    values = {(c, w): tuple(w*covered for covered in table)
              for c, table in tables.items() for w in weights}
    hist = Counter()
    repeated = identical = 0
    for rows in finite_instances(n, [m], weights, repeats=True):
        scores = list(map(sum, zip(*(values[row] for row in rows))))
        optimum = max(scores)
        penalty = sum(w for _, w in rows)-optimum
        hist[penalty] += 1
        repeated += len({c for c, _ in rows}) < m
        identical += len(set(rows)) < m
        for name, solver in solvers.items():
            answer = solver.solve(rows)
            chosen = answer["true"]
            if chosen != sorted(set(chosen)) or any(not 1 <= v <= n for v in chosen):
                raise AssertionError((name, rows, "invalid witness", chosen))
            bits = sum(1 << (v-1) for v in chosen)
            if answer["reward"] != optimum or answer["penalty"] != penalty or scores[bits] != optimum:
                raise AssertionError((name, rows, optimum, answer))
    return dict(kept=sum(hist.values()), repeated=repeated, identical=identical, penalties=hist)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis")
    parser.add_argument("--reuse", action="store_true", help="replay both finite proofs instead of synthesizing")
    args = parser.parse_args()
    start = time.monotonic()
    folder = args.out.resolve()
    local, full = "finite-weights-local", "finite-all-weights"
    solvers, reports = {}, {}
    for name in ("root", "triples-fit", local, full):
        print(f"Checking {name}", flush=True)
        solvers[name], reports[name] = experiment(folder, name, args.reuse)
    require(reports[full]["inputs"] == 1222568958 and reports[full]["raw"] == 7218529777 and
            reports[full]["bound"]["price_and_size_optimal"], "incomplete full census")
    bound = reports[local]["bound"]
    q = Fraction(reports[local]["q"])
    require(bound["tight"] and Fraction(bound["price"]) == q**-2+q**-3 and
            len(bound["pairs"]) == 3 and all(p["slots"] == p["required"] == 5 for p in bound["pairs"]),
            "missing weighted lower bound")
    checked = time.monotonic()
    domain = solvers[local].config["domain"]
    results = {}
    for n in domain["variables"]:
        for m in domain["clauses"]:
            key = f"{n}/{m}"
            stats = results[key] = differential(n, m, domain["weights"], solvers)
            expected = reports[local]["normalization"][key]
            require(stats["kept"] == expected["kept"] and expected == reports[full]["normalization"][key],
                    f"incomplete differential for {key}")
            print(f"{key} verified {stats['kept']} inputs, {stats['repeated']} with repeated bodies", flush=True)
    totals = {k: sum(v[k] for v in results.values()) for k in ("kept", "repeated", "identical")}
    require(totals == dict(kept=1178846, repeated=331246, identical=227336), "wrong local domain")
    totals["valuations"] = sum(row["kept"] << int(key.split("/")[0]) for key, row in results.items())
    save(folder/"weights-report.json", dict(experiments=reports, differential=results, totals=totals,
         preparation_seconds=checked-start, differential_seconds=time.monotonic()-checked))
    print(f"Verified all four strategies on {totals['kept']} weighted inputs.", flush=True)


if __name__ == "__main__":
    main()
