import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_generator import ROOT, run
from verifier.check import unique_json_object
from verifier.formula import input_formula
from verifier.v2 import Replay, rank, verify
from verifier.v2.fold import PROFILE, check_catalog, guard_delete


class FoldTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = json.loads((ROOT / "obj/fold.json").read_text(),
                                 object_pairs_hook=unique_json_object)
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), "", "generate-v2", "--target", "13803/10000",
                         "--profile", PROFILE)
        if result.returncode:
            raise AssertionError(result.stderr)
        cls.lines = result.stdout.splitlines()
        cls.nodes = list(map(json.loads, cls.lines))

    def test_domain_and_optimality(self):
        self.assertEqual(check_catalog(self.catalog), (228, 99))
        bad = copy.deepcopy(self.catalog)
        key = next(iter(bad["rules"]))
        bad["rules"][key]["minimum"] += 1
        with self.assertRaisesRegex(ValueError, "minimum"):
            check_catalog(bad)
        del bad["rules"][key]
        with self.assertRaisesRegex(ValueError, "incomplete"):
            check_catalog(bad)

    def test_concrete_application_and_recovery(self):
        cases = "".join(f'{int(r["minimum"] < len(k.split()))} {k}\n'
                        for k, r in self.catalog["rules"].items())
        result = subprocess.run([ROOT / "obj/cpp_tests", "--fold"], input=cases,
                                capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("10098 folds checked", result.stdout)

    def test_generator_and_child(self):
        report, costs = verify(self.lines, PROFILE)
        self.assertGreater(report["rewrites"]["fold"], 0)
        self.assertEqual(report["status"], "conditional")
        self.assertTrue(all(cost <= 1 for cost in costs.values()))
        with self.assertRaises(ValueError):
            verify(self.lines)
        fold = next(n for n in self.nodes if n["kind"] == "fold" and len(n["groups"]) == 1)
        child = next(n for n in self.nodes if n.get("id") == fold["alternatives"][0]["child"])
        self.assertTrue(any("min" in c["weight"] and c["tails"] and not c["literals"]
                            for c in child["formula"]["clauses"]))

    def test_tampering(self):
        index = next(i for i, n in enumerate(self.nodes) if n["kind"] == "fold"
                     and len(n["groups"]) > 1 and n["groups"][0]["head"])
        node = self.nodes[index]
        child_id = node["alternatives"][0]["child"]
        child = next(i for i, n in enumerate(self.nodes) if n.get("id") == child_id)
        merged = next(i for i, c in enumerate(self.nodes[child]["formula"]["clauses"])
                      if "min" in c["weight"])
        mutations = [
            (0, ["objective"], "minimize-penalty"),
            (index, ["groups", 1, "ids"], node["groups"][0]["ids"]),
            (index, ["groups", 0, "ids"], []),
            (index, ["groups", 0, "ids"], [999]),
            (index, ["groups", 0, "head"], node["internal"][:1]),
            (index, ["groups", 0, "head"], []),
            (index, ["alternatives", 0, "offset"], {"integer": "0"}),
            (child, ["formula", "clauses", merged, "weight"], {"integer": "1"}),
            (child, ["formula", "clauses", merged, "tails"], []),
        ]
        for i, path, value in mutations:
            with self.subTest(path=path, value=value):
                lines = self.lines.copy()
                record = obj = json.loads(lines[i])
                for field in path[:-1]:
                    obj = obj[field]
                obj[path[-1]] = value
                lines[i] = json.dumps(record)
                with self.assertRaises(ValueError):
                    verify(lines, PROFILE)

    def test_guard_progress_and_context(self):
        formula = input_formula([(-1, 2), (-2, -1), (1,)])
        child, offset = guard_delete(formula, [-1, 2, 1])
        self.assertEqual((rank(formula), rank(child), offset), ((3, 5), (3, 4), 0))
        with self.assertRaisesRegex(ValueError, "unguarded"):
            guard_delete(input_formula([(-1, 2), (-2, -1), (1, 2)]), [-1, 2, 1])
        # A guard can simplify inside a strategy but cannot loop back to itself.
        replay = Replay(self.nodes[0], PROFILE)
        snapshot = dict(next_id=4, clauses=[
            dict(id=c.id, literals=list(c.literals), tails=[dict(id=c.id, kind="any")],
                 weight=dict(input=c.id)) for c in formula.clauses])
        replay.nodes[1] = dict(id=1, kind="guard_delete", formula=snapshot, cost=[1, 1],
                               guard=[-1, 2, 1], alternatives=[
                                   dict(child=1, powers=[0], offset={"integer": "0"})])
        with self.assertRaisesRegex(ValueError, "cycle"):
            replay.strategy(1, formula, ("balanced22",), rank(formula), 3)

    def test_two_tail_comparisons(self):
        from two_tail import synthesize
        from verifier.v2.fold import check_two_tail
        # The two mixed clauses can be paid separately or by losing a unit.
        for weight, relation in [(4, "<"), (5, "="), (6, "=")]:
            source = [dict(head=[1], tails=[1], weight=2), dict(head=[1], tails=[2], weight=3),
                      dict(head=[-1], tails=[], weight=weight)]
            result = synthesize(source)
            self.assertEqual(result["comparison"], relation)
            check_two_tail(result)
        for a, b in [(0, 0), (0, 1), (2, 0), (1, 3)]:
            source = [dict(head=[1], tails=[1], weight=12), dict(head=[2], tails=[2], weight=12),
                      dict(head=[-1, -2], tails=[], weight=5)]
            if a:
                source.append(dict(head=[-1], tails=[], weight=a))
            if b:
                source.append(dict(head=[-2], tails=[], weight=b))
            result = synthesize(source)
            self.assertEqual(result["comparison"], ">")
            check_two_tail(result)
            result["comparison"] = "="
            with self.assertRaises(ValueError):
                check_two_tail(result)
