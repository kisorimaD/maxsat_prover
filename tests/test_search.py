"""Regression and adversarial replay for the three stage-five experiments."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random

from component_graphs import check_graphs

from minones.components import sat_leaf, solver
from minones.solve import satisfied
from priority.solve import Solver, read_wcnf
from search.coupled import recover
from search.features import Feature
from search.policy import orders
from search.signed import generate
from search.witness import contact, repeat
from signed.conditions import as_signed, assignment
from verifier.v2 import (
    COMPONENTS_PROFILE,
    MINONES_PROFILE,
    PRIORITY_PROFILE,
    SIGNED_PROFILE,
    verify,
)
from verifier.v2.repair import coupled
from verifier.v2.tangent import verify_dual

ROOT = Path(__file__).resolve().parents[1]
RESULTS = os.getenv("SEARCH_RESULTS")


def proof(profile):
    if RESULTS:
        name = "components" if profile == COMPONENTS_PROFILE else "signed"
        path = Path(RESULTS) / name / "proof.jsonl"
    else:
        path = ROOT / "certificates" / (profile + ".jsonl")
    return list(map(json.loads, path.read_bytes().splitlines()))


def replay(rows, profile):
    return verify(map(json.dumps, rows), profile)[0]


class Search(unittest.TestCase):
    def test_orders_features_and_probe(self):
        self.assertEqual(orders(("a", "b"), (("a", ("b",)), ("b", ("a",)))), ())
        self.assertEqual(len(orders(("a", "b", "c"), (("b", ("a", "c")),))), 4)
        f = read_wcnf(ROOT / "tests/fixtures/priority/mixed-g5.wcnf")
        self.assertEqual(Feature("degree", 4, 4).evaluate(f), 10)
        self.assertEqual(Feature("rare-width", 1, 1, "capped_count", 2).evaluate(f), 2)
        self.assertEqual(Feature("neighbour-degree", 3, 3, "exists").proof_scope(), "ranking-only")
        with Solver(probe=True) as s:
            trials = contact(s)["trials"]
            self.assertGreater(F(trials[0]["ratio"]), 1)
            self.assertLess(F(trials[1]["ratio"]), 1)
            self.assertEqual(s.optimum(f), 258320)
            self.assertEqual(
                s.optimum(f + tuple((tuple(100 * x for x in c), w) for c, w in f)), 2 * 258320
            )
            info = repeat(s, 3)
            variants = info["variants"]
            self.assertEqual(variants["weighted=False,rename=False"]["1"]["drops"], [5, 1])
            self.assertEqual(variants["weighted=False,rename=False"]["12"]["drops"], [5, 20])
            self.assertEqual(variants["weighted=False,rename=True"]["1"]["drops"], [5, 20])
            self.assertEqual(variants["weighted=True,rename=False"]["12"]["drops"], [5, 5])
            self.assertLess(F(info["probe"]["ratio"]), 1)

    def test_tangent(self):
        terms = {"test": [[-1, 0, 0, 0, 0, 0]] * 2}
        data = dict(kind="dual", lower="3/2", weights={"test": "3/4"})
        self.assertGreater(F(verify_dual(data, [F(2)] * 6, terms)["gap"]), 0)
        data["weights"]["test"] = "1"
        with self.assertRaisesRegex(ValueError, "tangent"):
            verify_dual(data, [F(2)] * 6, terms)

    def test_hidden_coupled(self):
        self.assertGreater(recover(2)[0], 1)
        cost, actions, _ = recover()
        actions = json.loads(json.dumps(actions))
        self.assertEqual(cost, coupled(actions, F(625, 1486), F(7611, 10000), manual=False))
        self.assertEqual(len(actions), 5)
        self.assertLess(cost, 1)
        actions[0][0] = [7, 2]
        with self.assertRaisesRegex(ValueError, "aliases"):
            coupled(actions, F(625, 1486), F(7611, 10000), manual=False)

    def test_bounded_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = [sys.executable, "-m", "search.driver", "--profile", MINONES_PROFILE, "--out", tmp]
            subprocess.run(args, cwd=ROOT, check=True, capture_output=True)
            out = Path(tmp)
            data = (out / "proof.jsonl").read_bytes()
            for extra in [["--templates", "0"], ["--depth", "2"], ["--seconds", "0.001"]]:
                result = subprocess.run(args + extra, cwd=ROOT, capture_output=True)
                self.assertEqual(result.returncode, 1)
                self.assertEqual((out / "proof.jsonl").read_bytes(), data)
                self.assertTrue(json.loads((out / "report.json").read_bytes())["remaining"])

    def test_component_certificate(self):
        rows = proof(COMPONENTS_PROFILE)
        report = replay(rows, COMPONENTS_PROFILE)
        self.assertEqual(report["requests"], 117356)
        self.assertEqual(report["counter_checks"], 642)
        self.assertEqual(report["status"], "conditional")
        self.assertEqual(check_graphs(solver, 0)[0], 113)
        rows[1]["proof"]["weights"]["pair"].clear()
        with self.assertRaises(ValueError):
            replay(rows, COMPONENTS_PROFILE)
        rows[0]["lemmas"].pop()
        with self.assertRaisesRegex(ValueError, "dependency"):
            replay(rows, COMPONENTS_PROFILE)

    def test_component_solver(self):
        weights = proof(COMPONENTS_PROFILE)[1]["proof"]["weights"]
        rng = Random(72)
        for _ in range(160):
            n = rng.randrange(1, 8)
            f = [
                tuple(
                    rng.choice([-1, 1, 1]) * v
                    for v in rng.sample(range(1, n + 1), rng.randrange(1, min(3, n) + 1))
                )
                for _ in range(rng.randrange(15))
            ]
            k = rng.randrange(n + 1)
            valid = any(
                t.bit_count() <= k and satisfied(f, {j + 1 for j in range(n) if t >> j & 1})
                for t in range(1 << n)
            )
            for ans in [solver.solve(f, k, weights), sat_leaf.solve(f, k)]:
                self.assertEqual(valid, ans is not None, (k, f))
                if ans is not None:
                    self.assertTrue(len(ans) <= k and satisfied(f, ans))

    def test_signed(self):
        rows = proof(SIGNED_PROFILE)
        report = replay(rows, SIGNED_PROFILE)
        self.assertEqual(
            (report["templates"], report["covers"], len(report["graph_cases"])), (20, 17, 3)
        )
        self.assertEqual(F(report["q"]), F("1.51288"))
        for tau in [F(3, 2), F(5), F(6), F(10)]:
            rows[1]["proof"] = generate(tau)
            self.assertEqual(F(replay(rows, SIGNED_PROFILE)["tau"]), tau)
        for key in ["credit", "closed"]:
            broken = proof(SIGNED_PROFILE)
            broken[1]["proof"]["graph"][key].pop()
            with self.assertRaises(ValueError):
                replay(broken, SIGNED_PROFILE)
        for key, sub, value in [
            ("local", "common", []),
            ("graph", "q", "1.51287"),
            ("golden", "vectors", [[1, 1]]),
            ("golden", "decimal", "1.61803"),
        ]:
            broken = proof(SIGNED_PROFILE)
            broken[1]["proof"][key][sub] = value
            with self.assertRaises(ValueError):
                replay(broken, SIGNED_PROFILE)

    def test_signed_answers(self):
        common = {
            (r["pivots"], tuple(r["heads"])): r
            for r in proof(SIGNED_PROFILE)[1]["proof"]["local"]["common"]
        }
        rng = Random(5)
        for _ in range(250):
            n = rng.randrange(1, 7)
            f = [
                (
                    rng.choice(["or", "and"]),
                    rng.choice([1, 1, 7, 9]),
                    [rng.choice([-1, 1]) * rng.randrange(1, n + 1) for _ in range(rng.randrange(5))],
                )
                for _ in range(rng.randrange(15))
            ]

            def value(bits):
                return sum(
                    w
                    for op, w, c in f
                    if (all if op == "and" else any)((x > 0) == bits[abs(x) - 1] for x in c)
                )

            expected = max(map(value, product([False, True], repeat=n)))
            inst = as_signed(f)
            self.assertEqual(len(inst.clauses), len(f))
            for mode in [None, common]:
                ans, x = assignment(f, mode)
                self.assertEqual(expected, ans)
                self.assertEqual(ans, value([j + 1 in x for j in range(n)]))

    def test_standalone(self):
        for profile in [COMPONENTS_PROFILE, SIGNED_PROFILE]:
            path = ROOT / "certificates" / (profile + ".jsonl")
            subprocess.run(
                [sys.executable, "-S", ROOT / "verify_certificate_v2.py", path, "--profile", profile],
                check=True,
                capture_output=True,
            )

    def test_search_outputs(self):
        if not RESULTS:
            # Standard suite checks both published artifacts. The Make
            # search target additionally regenerates the optimizer outputs.
            return
        path = Path(RESULTS) / "weighted"
        report, _ = verify((path / "proof.jsonl").read_bytes().splitlines(), PRIORITY_PROFILE)
        self.assertEqual(F(report["dual"]["lower"]), F("1.302747233496477"))
        self.assertEqual(F(report["dual"]["upper"]), F("1.302747233496478"))
        meta = json.loads((path / "report.json").read_bytes())
        self.assertEqual(meta["comparison"]["ring"]["nodes"], 255)
        self.assertEqual(len(meta["comparison"]["active"]), 3)
        recovered, _ = verify(
            (Path(RESULTS) / "minones/proof.jsonl").read_bytes().splitlines(), MINONES_PROFILE
        )
        self.assertIn("coupled", recovered["synthesized"])
        self.assertNotIn("coupled (five branches)", recovered["manual"])
