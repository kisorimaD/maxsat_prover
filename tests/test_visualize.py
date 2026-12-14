"""Regression tests for the verified data behind the standalone explorer."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import unittest

from priority.generate import generate
from visualize import encode, explore, page
from visualizer.execution import execution, FIXTURES

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / "maxsat_prover"


class Explorer(unittest.TestCase):
    def test_priority(self):
        rows = list(generate(EXE, "5211/4000"))
        model = explore("\n".join(map(json.dumps, rows)))
        report = model["report"]
        self.assertEqual(len(model["rows"]), 667)
        self.assertEqual(len(model["decisions"]), 20)
        self.assertEqual(model["q"], "1.30275")
        worst = model["rows"][0]
        self.assertEqual(worst["id"], "singleton-branch/5/1/binary=0")
        cost = Fraction(*report["maximum"])
        self.assertEqual(Fraction(worst["exact"]), cost)
        self.assertEqual(worst["slack"], float(1-cost))
        self.assertAlmostEqual(sum(worst["terms"]), float(cost))
        self.assertEqual(report["status"], "conditional")
        decisions = {tuple(d["path"]): d["action"] for d in model["decisions"]}
        for run in model["runs"]:
            for node in run["nodes"]:
                self.assertEqual(decisions[tuple(node["path"])], node["action"])
                self.assertFalse(node.get("truncated"))
        nodes = model["runs"][0]["nodes"]
        self.assertEqual(len(nodes), 15)
        root = nodes[0]
        self.assertEqual(root["action"], "singleton-branch")
        self.assertEqual(len(root["formula"]), 23)
        for index, value, size, charge, effect in zip(root["children"], [1, -1], [18, 22],
                                                       [39, 0], worst["effects"], strict=True):
            child = nodes[index]
            self.assertEqual(child["assignment"], [value])
            self.assertEqual(child["penalty"], charge)
            self.assertEqual(len(child["formula"]), size)
            self.assertEqual(child["action"], "split")
            delta = [y-x for x, y in zip(root["features"], child["features"])]
            self.assertEqual(delta, effect["powers"])
        # A supplied cost cannot bypass independent replay.
        next(r for r in rows if r.get("id") == worst["id"])["cost"] = [1, 1]
        with self.assertRaisesRegex(ValueError, "mass"):
            explore("\n".join(map(json.dumps, rows)))

    def test_execution_boundaries(self):
        source = (FIXTURES / "mixed-g5.wcnf").read_text()
        nodes = execution(source, limit=2)
        self.assertEqual(len(nodes), 1)
        self.assertTrue(nodes[0]["truncated"])
        self.assertEqual(nodes[0]["children"], [])
        leaf, = execution("p wcnf 1 2\n3 1 0\n4 -1 0\n")
        self.assertEqual(leaf["action"], "tiny")
        self.assertEqual(leaf["penalty"], 3)
        self.assertEqual(leaf["formula"], ())
        for invalid in ("", "1 1", "1 1 0\n"*257, "0 1 0"):
            with self.assertRaises(ValueError):
                execution(invalid)

    def test_legacy_and_graph(self):
        raw = subprocess.check_output([EXE, "generate"], input="sqrt2 0\n", text=True, stderr=subprocess.PIPE)
        log = explore(raw)
        header, *cases = map(json.loads, raw.splitlines())
        header.pop("case_count")
        tree = explore(json.dumps(dict(header, cases=cases), indent=2))
        self.assertEqual(log, tree)
        self.assertEqual(tree["q"], "√2")
        self.assertEqual(len(tree["rows"]), 14)
        for profile in ("weighted-compat-v1", "weighted-fold-v2"):
            with self.subTest(profile=profile):
                stream = subprocess.check_output(
                    [EXE, "_v2-worker", "13803/10000", "3", "2", profile], text=True)
                model = explore(stream)
                self.assertEqual(len(model["rows"]), 472)
                self.assertEqual(max(Fraction(r["exact"]) for r in model["rows"]),
                                 Fraction(*model["report"]["maximum"]))
                for row in model["rows"]:
                    if "node" in row:
                        self.assertIn(row["node"], model["nodes"])

    def test_export(self):
        model = explore((ROOT / "certificates/signed-conditions-v2.jsonl").read_text())
        model["filename"] = "</script><script>alert(1)</script>"
        html = page(model)
        self.assertNotIn(model["filename"], html)
        self.assertNotIn("/*data*/", html)
        self.assertIn("signed-conditions-v2", html)
        self.assertEqual(json.loads(encode([2**100])), [str(2**100)])

    def test_invalid_inputs(self):
        for data in ("", "[]", "{}", '{"profile":"a","profile":"b"}'):
            with self.assertRaises(ValueError):
                explore(data)
