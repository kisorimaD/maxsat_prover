"""Weighted round trip, arithmetic boundaries, and certificate tampering."""

from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from stitch_certificate import assemble_certificate
from verifier.check import VerificationError, load_and_check
from verifier.check import check_certificate
from verifier.formula import parse_formula, parse_weight
from verifier.semantic import check_cover, group_images

ROOT = Path(__file__).resolve().parents[1]
BELOW = 14142135623730950488
ABOVE = BELOW + 1
DENOMINATOR = 10 ** 19


def generate(target, depth=1, inspections=0):
    return subprocess.run([str(ROOT / "maxsat_prover"), "generate"],
                          input=f"{target} {depth} {inspections}\n",
                          text=True, capture_output=True, timeout=30)


def evaluate(weight, inputs):
    if type(weight) is int:
        return weight
    op, *args = weight
    if op == "input":
        return inputs[args[0]]
    return {"sum": sum, "min": min, "max": max}[op](evaluate(arg, inputs) for arg in args)


def brute(formula, inputs, tails):
    variables = sorted({abs(lit) for c in formula.clauses for lit in c.literals})
    candidates = []
    for bits in product((-1, 1), repeat=len(variables)):
        satisfied = {v * bit for v, bit in zip(variables, bits)}
        candidates.append(sum(evaluate(c.weight, inputs) for c in formula.clauses
                              if satisfied.intersection(c.literals) or any(tails[t] for t, _ in c.tails)))
    return max(candidates)


class WeightedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = generate("sqrt2")
        if result.returncode:
            raise AssertionError(result.stderr)
        cls.log = result.stdout
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            log, proof = cwd / "weighted.jsonl", cwd / "proof.json"
            log.write_text(cls.log)
            assemble_certificate(log, proof)
            cls.cert = json.loads(proof.read_text())

    def test_roundtrip(self):
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            proof = cwd / "proof.json"
            proof.write_text(json.dumps(self.cert))
            checker = load_and_check(proof)
            self.assertEqual(len(checker.vectors), 14)
            self.assertEqual(checker.vectors[("balanced22",)], (2, 2))
            self.assertEqual(checker.max_weight, (1, 0))
            self.assertEqual(checker.assumptions, [])
            # The checker must run without third-party packages.
            result = subprocess.run([sys.executable, "-S", str(ROOT / "verify_certificate.py"), str(proof)],
                                    cwd=cwd, text=True, capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("templates=12", result.stdout)
            self.assertEqual((cwd / "verification_assumptions.json").read_text(), "[]")

    def test_exact_target(self):
        self.assertEqual(BELOW / DENOMINATOR, ABOVE / DENOMINATOR)
        self.assertLess(BELOW ** 2, 2 * DENOMINATOR ** 2)
        self.assertGreater(ABOVE ** 2, 2 * DENOMINATOR ** 2)
        result = generate(f"{BELOW}/{DENOMINATOR}")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Unresolved (2,2): [2,2]", result.stderr)
        self.assertEqual(result.stdout, "")
        result = generate(f"{ABOVE}/{DENOMINATOR}")
        self.assertEqual(result.returncode, 0, result.stderr)
        cert = deepcopy(self.cert)
        cert["target"] = {"numerator": ABOVE, "denominator": DENOMINATOR}
        check_certificate(cert)
        cert["target"]["numerator"] = BELOW
        with self.assertRaisesRegex(ValueError, "branching vector .* violates"):
            check_certificate(cert)

    def test_truncated_log_and_missing_case(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "weighted.jsonl"
            log.write_text("\n".join(self.log.splitlines()[:-1]))
            with self.assertRaisesRegex(ValueError, "incomplete"):
                assemble_certificate(log, Path(directory) / "proof.json")
        cert = deepcopy(self.cert)
        cert["cases"].pop()
        with self.assertRaisesRegex(ValueError, "missing weighted cases"):
            check_certificate(cert)
        cert["cases"].append(cert["cases"][0])
        with self.assertRaisesRegex(ValueError, "duplicate weighted case"):
            check_certificate(cert)

    def test_reject_tampering(self):
        for corruption in ("weight", "tail", "drop_tail_only", "offset", "decrease", "call", "import"):
            with self.subTest(corruption=corruption):
                cert = deepcopy(self.cert)
                root = cert["cases"][0]["proof"]
                left = root["alternatives"][0]
                residual = left["proof"]["formula"]["clauses"]
                if corruption == "weight":
                    # Even a permutation of otherwise valid symbols is detected.
                    c, d = root["formula"]["clauses"][:2]
                    c["weight"], d["weight"] = d["weight"], c["weight"]
                elif corruption == "tail":
                    residual[0]["tails"][0]["id"] += 100
                elif corruption == "drop_tail_only":
                    residual.pop()
                elif corruption == "offset":
                    left["offset"] = {"integer": "9"}
                elif corruption == "decrease":
                    left["decrease"] += 1
                elif corruption == "call":
                    del root["pivot"], root["alternatives"]
                    root["kind"] = "call"
                else:
                    root["kind"] = "lemma3"
                with tempfile.TemporaryDirectory() as directory:
                    proof = Path(directory) / "proof.json"
                    proof.write_text(json.dumps(cert))
                    with self.assertRaises(VerificationError):
                        load_and_check(proof)

    def test_bad_cover_rows(self):
        cert = deepcopy(self.cert)
        root = next(item["proof"] for item in cert["cases"] if item["proof"]["kind"] == "cover")
        root["alternatives"] = [dict(root["alternatives"][0], rows=[0, 1, 2])]
        with self.assertRaisesRegex(ValueError, "not a full product"):
            check_certificate(cert)
        balanced = parse_formula(cert["cases"][0]["proof"]["formula"])
        with self.assertRaisesRegex(ValueError, "misses undominated row"):
            check_cover(balanced, [1], {0})
        self.assertEqual(group_images([1, 2], [1, 2]), {1: 1, 2: -1})

    def test_pointwise_optimum_identities(self):
        # Independent test oracle only; the checker itself does not sample weights.
        def visit(node, inputs, tails):
            local = brute(parse_formula(node["formula"]), inputs, tails)
            if node["kind"] != "call":
                best = max(evaluate(parse_weight(a["offset"]), inputs) + visit(a["proof"], inputs, tails)
                           for a in node["alternatives"])
                self.assertEqual(local, best)
            return local

        for case in self.cert["cases"]:
            top = case["proof"]
            ids = [c["id"] for c in top["formula"]["clauses"]]
            for weights in ([42] * len(ids), [1 << (600 + i) for i in ids],
                            [(1 << 601) + i for i in reversed(ids)]):
                for bits in product((False, True), repeat=len(ids)):
                    visit(top, dict(zip(ids, weights)), dict(zip(ids, bits)))
        self.assertEqual(parse_weight({"integer": "1" + "0" * 5000}), 10 ** 5000)


class WeightedRefinementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = generate("13803/10000", 3, 2)
        if result.returncode:
            raise AssertionError(result.stderr)
        cls.report = result.stderr
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            log, proof = cwd / "weighted.jsonl", cwd / "proof.json"
            log.write_text(result.stdout)
            assemble_certificate(log, proof)
            cls.cert = json.loads(proof.read_text())

    def test_strictly_smaller_base(self):
        checker = check_certificate(self.cert)
        self.assertEqual(len(checker.vectors), 472)  # 470 leaf strategies and two analytic vectors
        self.assertEqual(checker.inspections, 4)
        self.assertLess(checker.target ** 2, 2)
        self.assertEqual(checker.max_weight, checker.weight((4, 1)))
        self.assertIn("inspection=1 visited=40 covered=37 unresolved=3", self.report)
        self.assertIn("inspection=2 visited=422 covered=422 unresolved=0", self.report)
        self.assertIn("max branching depth of covered strategies: 2", self.report)
        self.assertEqual(checker.assumptions, [])

    def test_incomplete_or_unsound_inspections_rejected(self):
        cert = deepcopy(self.cert)
        coverage = cert["cases"][0]["coverage"]
        removed = coverage["children"].pop()
        with self.assertRaisesRegex(ValueError, "missing inspection choices"):
            check_certificate(cert)
        coverage["children"].append(coverage["children"][0])
        with self.assertRaisesRegex(ValueError, "duplicate inspection choice"):
            check_certificate(cert)
        coverage["children"][-1] = removed
        choice = next(child["choice"] for child in coverage["children"] if child["choice"] != "empty")
        choice["degrees"] = [3, 1]
        with self.assertRaisesRegex(ValueError, "unexpected .* inspection choice"):
            check_certificate(cert)

    def test_strategy_limit_is_not_a_certificate(self):
        result = generate("13803/10000", 3, 1)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertIn("3 unresolved balanced leaves", result.stderr)
        result = generate("69/50", 3, 2)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertIn("Unresolved strict dispatcher case: [4,1]", result.stderr)
        self.assertIn("0 unresolved balanced leaves", result.stderr)
