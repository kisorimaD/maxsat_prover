"""Verify the minimum exposure depth and tight two-exposure price for n=3."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from synthesis.io import save
from synthesis.language import WEIGHTED, digest, normalize, read_json, require
from synthesis.replay import check
from synthesis.weighted import Solver
from test_synthesis import finite_instances, oracle


def experiment(out, name, reuse):
    source = ROOT/"experiments"/(name+".json")
    cfg = normalize(read_json(source.read_bytes()))
    folder = out/name
    one = cfg["limits"]["inspections"] == 1
    if not reuse:
        command = [sys.executable, "-E", "-S", "-m", "search.synthesize",
                   "--config", source, "--out", folder]
        if one:
            command.extend(["--states", "100000"])
        proc = subprocess.run(command, cwd=ROOT)
        require(proc.returncode == int(one), f"unexpected synthesis result for {name}")
    proof = (folder/"candidate.jsonl").read_bytes()
    header, row, _ = proof.splitlines()
    require(cfg == read_json(header)["config"], "unexpected observation catalogue")
    tree = read_json(row)["tree"]
    # Reuse requires a fresh check when the artifact came from a previous run.
    # In a fresh synthesis the publishing process already did that check.
    if reuse:
        report = check(proof, WEIGHTED)
    else:
        report = json.loads((folder/"report.json").read_text())
        require(report["optimization"] == ("optimal-on-declared-bench" if cfg["mode"] == "optimize"
                                           else "reachability"),
                "incomplete optimization")
    require(report["tree_sha256"] == digest(tree) and report["inputs"] == 174384, "unexpected experiment")
    result = {k: report[k] for k in ("status", "maximum", "nodes", "open", "tree_sha256", "inspections")}
    result["leaves"] = len(report["leaves"])
    if one:
        bound = report["bench_lower_bound"]
        require(report["status"] == "incomplete" and report["open"] == 332 and
                all(o["reason"] == "expensive" for o in report["obligations"]), "wrong open obligations")
        require(bound["price_and_size_optimal"] and Fraction(bound["price"]) > 1 and
                bound["minimum_nodes_at_bound"] == report["nodes"] == 40564, "missing lower bound")
        require([a["site"] for a in bound["alternatives"]] == [None, 0, 1, 2], "incomplete position set")
        result["bound"] = bound
    else:
        require(report["status"] == "verified" and Fraction(report["maximum"]) <= 1 and
                all(len(leaf["path"]) <= 3 for leaf in report["leaves"]), "missing two-exposure proof")
        if cfg["mode"] == "optimize":
            bound = report["bench_lower_bound"]
            require(bound["tight"] and bound["price"] == report["maximum"] and
                    sorted(x["drop"] for x in bound["products"]) == [3, 4, 6, 6] and
                    len(bound["pairs"]) == 3 and all(p["required"] == p["slots"] for p in bound["pairs"]),
                    "missing independent full-information bound")
            result["bound"] = bound
    return Solver(cfg, tree), result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis")
    parser.add_argument("--reuse", action="store_true", help="replay existing candidates before solving")
    args = parser.parse_args()
    start = time.monotonic()
    folder = args.out.resolve()
    single, one = experiment(folder, "finite-3-inspect", args.reuse)
    double, two = experiment(folder, "finite-3-two", args.reuse)
    optimal, best = experiment(folder, "finite-3-opt", args.reuse)
    for field in ("domain", "target", "measure", "predicates", "select", "inspect", "actions", "lemmas", "terminals"):
        require(single.config[field] == double.config[field] == optimal.config[field], f"different {field}")
    require(Fraction(best["maximum"]) < Fraction(two["maximum"]), "no improvement from optimization")
    checked = time.monotonic()
    count = 0
    for rows in finite_instances(3, range(1, 7)):
        # An expensive but fully specified action still preserves the
        # optimum. Only the two-exposure proofs license the requested q.
        require(single.solve(rows)["reward"] == double.solve(rows)["reward"]
                == optimal.solve(rows)["reward"] == oracle(rows),
                f"observation recovery mismatch on {rows}")
        count += 1
    require(count == 174384, "incomplete three-variable differential")
    result = dict(oracle=count, one=one, two=two, optimized=best, minimum_inspections=2,
                  preparation_seconds=checked-start, differential_seconds=time.monotonic()-checked)
    save(folder/"observation-report.json", result)
    print(f"Verified all three strategies on {count} inputs. Minimum depth is 2, best price is {best['maximum']}.")


if __name__ == "__main__":
    main()
