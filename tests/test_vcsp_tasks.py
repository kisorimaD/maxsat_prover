"""Language inclusion, exact costs and compatibility of declarative tasks."""

import json
import subprocess
import sys
import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

from vcsp.core import INF, assignments, load_instance, read
from vcsp.hard import policy
from vcsp.other import signed_policy
from vcsp.tasks import backend, baseline, envelope, instance, load
from verifier.vcsp.dispatch import verify
from verifier.vcsp.task import replay

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/fixtures"
TRIANGLE = FIX / "vcsp/triangle.json"


def task(name):
    return read(ROOT / "tasks" / (name + ".json"))


class TaskTests(unittest.TestCase):
    def test_existing_inputs(self):
        for profile, file in [
            ("minones", "minones/coupled.cnf"),
            ("weighted", "priority/mixed-g5.wcnf"),
            ("signed", "signed/example.gates"),
        ]:
            spec = task(profile)
            spec["name"] = "different name"
            self.assertEqual(backend(spec), profile)
            self.assertEqual(load(spec, FIX / file), load_instance(profile, FIX / file))

    def test_table_keys_and_conditions(self):
        spec = task("binary")
        sample = read(FIX / "vcsp/binary.json")
        f = instance(spec, sample)
        self.assertEqual(f.value({1}), Fraction(7, 2))
        self.assertEqual(f.value({2}), 2)
        sample["rows"][0][2]["$d"] = 5
        with self.assertRaisesRegex(ValueError, "condition"):
            instance(spec, sample)

    def test_reference(self):
        f = load(task("weighted-minones"), FIX / "vcsp/weighted-minones.json")
        self.assertEqual(baseline(f), {"cost": "5/2", "true": [2, 3]})
        self.assertIsNone(baseline(f, 2))
        f = load(task("max-cut"), TRIANGLE)
        self.assertEqual(baseline(f)["cost"], 1)
        spec = dict(task("max-cut"), variable_cost=[1, 0])
        self.assertEqual(baseline(instance(spec, {"n": 1, "rows": []})), {"cost": 0, "true": [1]})
        spec["variable_cost"] = [None, None]
        self.assertIsNone(baseline(instance(spec, {"n": 1, "rows": []})))

    def test_all_table_gate_recognitions(self):
        spec = task("vertex-cover")
        row = {"n": 2, "rows": [["edge", [-1, 2]]]}
        spec["functions"]["edge"]["negated"] = True
        for charge, table, executor in [
            ([0, 1], [None, 0, 0, 0], "minones"),
            ([0, 0], [4, 0, 0, 0], "weighted"),
            ([0, 0], [4, 4, 4, 0], "signed"),
            ([0, 0], [4, 4, 3, 0], "enumerate"),
            ([0, 0], ["1/2", 0, 0, 0], "enumerate"),
            ([0, 0], [None, 0, 0, 0], "enumerate"),
        ]:
            spec["variable_cost"] = charge
            spec["functions"]["edge"]["table"] = dict(zip(("00", "01", "10", "11"), table))
            self.assertEqual(backend(spec), executor)
            optimized = instance(spec, row)
            expanded = instance(spec, row, explicit=True)
            for x in assignments([1, 2]):
                self.assertEqual(optimized.value(x), expanded.value(x))

    def test_invalid_assignments(self):
        spec = task("vertex-cover")
        for args in ([1, 1], [-1, 2], [1], [1, 2, 3], [0, 1], [1, 3], [True, 2]):
            with self.assertRaises(ValueError):
                instance(spec, {"n": 2, "rows": [["edge", args]]})
        with self.assertRaises(ValueError):
            load(spec, FIX / "minones/coupled.cnf")
        bad = {"n": 2, "rows": [["clause", [1], {"weight": 0}]]}
        with self.assertRaises(ValueError):
            instance(task("weighted"), bad)
        with self.assertRaises(ValueError):
            instance(task("weighted-minones"), {"n": 1, "rows": [], "variables": [{}]})

    def test_validation(self):
        spec = task("vertex-cover")
        for edit in [
            {"negated": 1},
            {"extra": True},
            {"table": {"0": 0}},
            {"table": {"00": 0, "10": 0, "11": 1, "12": 1}},
            {"table": {"0": -1, "1": 0}},
            {"where": [[["$a"], "==", [1]]]},
            {"where": [[[2], "<=", [1]]]},
        ]:
            invalid = deepcopy(spec)
            invalid["functions"]["edge"].update(edit)
            with self.assertRaises(ValueError):
                backend(invalid)
        self.assertEqual(instance(spec, read(TRIANGLE)).value(set()), INF)

    def test_signed_ratio_both_levels(self):
        s = task("signed")
        doc = envelope(s, signed_policy(1, simple=True))
        with self.assertRaisesRegex(ValueError, "restriction"):
            verify(doc)
        s["ratio"] = 1
        self.assertEqual(verify(doc)["scope"], "restricted-weights")
        f = load(s, FIX / "signed/example.gates")
        self.assertEqual(f.profile, "signed")
        s["ratio"] = 4
        with self.assertRaisesRegex(ValueError, "ratio"):
            load(s, FIX / "signed/example.gates")

    def test_replay_corruption(self):
        doc = envelope(task("vertex-cover"), policy(single=True))
        self.assertEqual(verify(doc)["backend"], "minones")
        with self.assertRaises(ValueError):
            replay(doc, task("minones"))
        with self.assertRaises(ValueError):
            verify(dict(doc, task=task("signed")))
        with self.assertRaises(ValueError):
            verify(dict(doc, task=task("max-cut")))
        with self.assertRaises(ValueError):
            verify(dict(doc, policy=None))
        doc["policy"]["cases"].pop()
        with self.assertRaises(ValueError):
            verify(doc)

    def test_no_registration_cli(self):
        def run(*cmd, status=0):
            p = subprocess.run(
                [sys.executable, "-E", "-S", *cmd], cwd=ROOT, capture_output=True, text=True, check=False
            )
            self.assertEqual(p.returncode, status, p.stderr + p.stdout)
            return json.loads(p.stdout) if p.stdout else None

        with TemporaryDirectory() as d:
            spec = Path(d) / "anonymous.json"
            out = Path(d) / "policy.json"
            for name in ("vertex-cover", "max-cut"):
                data = task(name)
                data["name"] = "unknown"
                spec.write_text(json.dumps(data))
                run("-m", "vcsp", "policy", spec, "--out", out)
                run("verify_vcsp.py", out, "--task", spec)
                run("verify_vcsp.py", out, "--task", ROOT / "tasks/minones.json", status=1)
                result = run("-m", "vcsp", "solve", out, TRIANGLE, "--audit")
                self.assertEqual(result.get("ones", result.get("cost")), 2 if name == "vertex-cover" else 1)
                run("-m", "vcsp", "policy", spec, "--out", spec, status=1)
                self.assertEqual(read(spec), data)

    def test_compare_across_languages(self):
        from verifier.vcsp.comparison import FORMAT, compare

        def side(name, path):
            return {"task": task(name), "instance": read(FIX / "vcsp" / (path + ".json"))}

        a = side("minones", "before")
        for b, expected in [
            (side("minones", "after"), {"equivalent": False, "before": 1, "after": 0, "true": []}),
            (side("mixed", "charged"), {"equivalent": True, "rows": 4}),
        ]:
            result = compare(a, b, [1, 2])
            self.assertEqual(result, expected)
            doc = {"format": FORMAT, "left": a, "right": b, "ports": [1, 2], "result": result}
            self.assertEqual(verify(doc)["scope"], "fixed-tables")
            with self.assertRaises(ValueError):
                verify(doc, "minones")
            result["equivalent"] = not result["equivalent"]
            with self.assertRaises(ValueError):
                verify(doc)
        for ports in ([1, 1], [3], [0]):
            with self.assertRaises(ValueError):
                compare(a, b, ports)
