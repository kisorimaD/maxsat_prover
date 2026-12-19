"""Realize every cost rejection in the transfer table on a native instance.

Output one record per failed comparison, even if different orientations
lead to identical actions. Width and gate-type errors have no legal target
program to run and are counted separately.
"""

import json
import sys
import time
from argparse import ArgumentParser
from collections import Counter
from dataclasses import replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from synthesis.io import save, writer
from vcsp.core import INF, PROFILES, Formula, read, require
from vcsp.embedding import instantiate
from vcsp.pairs import catalog, orient
from vcsp.pattern import RULE
from vcsp.refute import refute
from vcsp.transfer import problem, transfer, translate
from verifier.vcsp.dispatch import verify


def check_solutions(solver, doc, replay):
    """Compare the policy to exhaustive replay before and after the edit."""

    def optimum(f):
        if f.offset == INF:
            return None
        # A nonzero offset is outside the native solver input. Keep it
        # when reevaluating the assignment on the actual residual.
        answer = solver.solve(replace(f, offset=0))
        return None if answer is None else f.value(answer["true"])

    f = Formula.parse(doc["input"])
    require(optimum(f) == replay["before"], "policy disagrees on the input")
    rule = doc["rule"]
    for action, bound in zip(rule["actions"], replay["branches"], strict=True):
        g = instantiate(f, rule["pattern"], action, doc["match"], doc["outside"])
        require(optimum(g) == bound["value"], "policy disagrees on an output")


def check(matrix, out, policies=None):
    require(
        matrix["format"] == "vcsp-transfer-1" and verify(matrix)["status"] == "verified", "invalid transfer"
    )
    rejected = Counter()
    summary = Counter()
    best = {}
    tested = 0
    solvers = {}
    if policies:
        from vcsp.runtime import Solver

        solvers = {p: Solver(read(policies / (p + ".json")), audit=True) for p in PROFILES}
    with writer(out / "cases.jsonl") as stream:
        # A rebuilt catalog and a JSON round trip can have different
        # insertion orders. Give both paths identical output and ties.
        for record in sorted(matrix["cases"], key=lambda r: (r["key"], r["signs"])):
            key, signs = record["key"], record["signs"]
            heads = orient(key.split(), signs)
            fold = matrix["catalog"]["rules"][key]
            for profile, trials in sorted(record["trials"].items()):
                p = problem(profile, heads)
                examples = {}
                for code, result in sorted(trials.items()):
                    tested += 1
                    if result.get("reject") != "cost":
                        summary[result.get("reject", "transferred")] += 1
                        continue
                    target = translate(p, fold, code)
                    require(target is not None, "missing proposal for a cost rejection")
                    # Several orientations can give the same edit when
                    # few selectors survive. Reuse construction only.
                    edit = json.dumps(target, sort_keys=True)
                    if edit not in examples:
                        rule = dict(format=RULE, pattern=p, actions=[target])
                        examples[edit], _ = refute(rule)
                    doc = examples[edit]
                    replay = verify(doc)
                    require(replay["scope"] == "counterexample", f"unrealized {profile} {key} {signs} {code}")
                    if solvers:
                        check_solutions(solvers[profile], doc, replay)
                    rejected[profile] += 1
                    details = dict(profile=profile, key=key, signs=signs, code=code, proof=doc)
                    stream.write(json.dumps(details, sort_keys=True, separators=(",", ":")) + "\n")
                    terms = doc["input"]["factors"]
                    size = len(terms), sum(len(c[1]) for c in terms)
                    if profile not in best or size < best[profile][0]:
                        best[profile] = size, doc
    require(rejected == {"weighted": 16, "signed": 1478, "minones": 1629}, "unexpected cost rejection census")
    require(
        tested == 6507 and summary == {"tail-type": 64, "width": 32, "transferred": 3288}, "unexpected census"
    )
    for profile, (_, doc) in best.items():
        save(out / (profile + ".json"), doc)
    return dict(compared=tested, realized=dict(rejected), checked_policies=sorted(solvers), **summary)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="an existing checked transfer matrix")
    parser.add_argument(
        "--policies", type=Path, help="cross-check input and output optima with these solvers"
    )
    parser.add_argument("--out", type=Path, default=ROOT / "obj/vcsp/counterexamples")
    args = parser.parse_args()
    start = time.monotonic()
    report = check(read(args.source) if args.source else transfer(catalog()), args.out, args.policies)
    print(json.dumps(dict(**report, seconds=round(time.monotonic() - start, 3)), sort_keys=True))
