"""Profile-free task synthesis, hostile certificates and exhaustive small oracles."""

import json
import subprocess
import sys
import unittest
from copy import deepcopy
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest.mock import patch

from vcsp.core import INF, encoded, price, read, total
from vcsp.table_solver import TableSolver
from vcsp.task_chain import chain, projection
from vcsp.task_synthesis import library, synthesize, transfer
from vcsp.tasks import envelope, instance
from verifier.vcsp.dispatch import verify

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/fixtures"


def task(name):
    return read(ROOT / "tasks" / (name + ".json"))


def sample(name):
    return read(FIX / "vcsp" / (name + ".json"))


def side(name, file):
    return {"task": task(name), "instance": sample(file)}


def check_solution(case, solver, data):
    f = instance(solver.task, data, explicit=True)
    opt = f.optimum()[0]
    answer = solver.solve(data)
    if opt == INF:
        case.assertIsNone(answer)
    else:
        case.assertEqual(answer["cost"], encoded(opt))
        case.assertEqual(f.value(set(answer["true"])), opt)


class Rules(unittest.TestCase):
    def test_domain_and_scope(self):
        spec = task("binary")
        doc = library(spec)
        self.assertEqual(verify(doc)["scopes"], {"universal": 2, "conditional": 4, "declared": 1})
        cut = doc["entries"][-1]
        self.assertEqual(cut["guard"]["conditions"], spec["functions"]["pair"]["where"])
        del spec["functions"]["pair"]["where"]
        with self.assertRaises(ValueError):
            verify(doc)
        report = verify(synthesize(spec, "cut"))
        self.assertEqual(report["status"], "incomplete")
        self.assertIn("pair", report["open"])
        self.assertNotIn("q", report)
        # One allowed negative literal reverses the inequality.
        spec = task("binary")
        spec["functions"]["pair"]["negated"] = True
        self.assertEqual(verify(synthesize(spec, "cut"))["status"], "incomplete")
        spec["functions"]["pair"]["where"][0][1] = "=="
        self.assertEqual(verify(synthesize(spec))["backend"], "cut")

    def test_transitivity_and_no_infinite_cancellation(self):
        spec = task("binary")
        pair = spec["functions"]["pair"]
        pair["where"] = [[["$a"], "<=", ["$b"]], [["$c"], ">=", ["$b"]]]
        entry = library(spec)["entries"][1]
        self.assertEqual(entry["guard"]["counts"], {"declared": 1, "conditional": 1})
        pair["where"] = [[["$a", "$b"], "<=", ["$c", "$b"]]]
        # b = infinity would make the premise true even if a > c.
        self.assertEqual(library(spec)["entries"][1]["guard"]["counts"], {"conditional": 2})
        data = {"n": 2, "rows": [["pair", [1, 2], {"$a": 2, "$b": None, "$c": 0, "$d": None}]]}
        check_solution(self, TableSolver(synthesize(spec), libraries=[library(spec)]), data)

    def test_transfer_matrix_and_executable_pins(self):
        old = library(task("binary"))
        spec = task("max-cut")
        spec["functions"]["other"] = {"table": {"0": 1, "1": 0}, "negated": False}
        doc = transfer(old, spec)
        scopes = verify(doc, task=spec)["scopes"]
        self.assertEqual(scopes, {"impossible": 5, "universal": 2, "incompatible": 7})
        with self.assertRaises(ValueError):
            verify(doc, task=task("binary"))
        for change in (
            lambda d: d["results"].pop(),
            lambda d: d["results"][0].update(entry=False),
            lambda d: d["results"][-1]["guard"].update(scope="universal"),
            lambda d: d["source"]["entries"][0]["action"].pop(),
        ):
            broken = deepcopy(doc)
            change(broken)
            with self.assertRaises(ValueError):
                verify(broken)
        target = task("binary")
        target["functions"]["renamed"] = target["functions"].pop("pair")
        target["functions"]["renamed"]["negated"] = True
        lib = transfer(old, target)
        solver = TableSolver(synthesize(target), libraries=[lib])
        row = ["renamed", [-1, 2], {"$a": 0, "$b": 1, "$c": 2, "$d": 2}]
        data = {"n": 2, "rows": [row]}
        self.assertEqual(solver.solve(data), {"true": [1], "cost": 0})
        self.assertEqual(solver.stats["prefer"], 1)
        # Same table, opposite signs: isolated preferences cannot justify a global pin.
        data["rows"].append(["renamed", [1, -2], row[2]])
        check_solution(self, solver, data)
        self.assertEqual(solver.stats["prefer"], 0)

    def test_no_profile_adapter(self):
        with patch("vcsp.tasks._profile", side_effect=AssertionError):
            spec = task("vertex-cover")
            doc = synthesize(spec)
            self.assertEqual(verify(doc)["backend"], "support")
            solver = TableSolver(doc, libraries=[library(spec)])
            self.assertEqual(solver.solve(sample("triangle"))["cost"], 2)


class Strategies(unittest.TestCase):
    def test_exhaust_binary_cut(self):
        # Exhaust the extended-valued submodular cone on a small grid,
        # including both forbidden diagonals and all-infinite rows.
        spec = task("binary")
        spec["variable_cost"] = ["$u", "$v"]
        solver = TableSolver(synthesize(spec))
        for t in product((0, "2/3", 3, None), repeat=4):
            a, b, c, d = list(map(price, t))
            if total((a, d)) > total((b, c)):
                continue
            row = dict(zip(("$a", "$b", "$c", "$d"), t))
            data = {
                "n": 3,
                "rows": [["pair", p, row] for p in ([1, 2], [3, 2], [2, 1])],
                "variables": [{"$u": 0, "$v": 1}, {"$u": 2, "$v": 0}, {"$u": None, "$v": 3}],
            }
            with self.subTest(table=t):
                check_solution(self, solver, data)

    def test_profile_formats_and_cross_factor_guard(self):
        for name, file in [
            ("minones", "minones/coupled.cnf"),
            ("weighted", "priority/mixed-g5.wcnf"),
            ("signed", "signed/example.gates"),
        ]:
            solver = TableSolver(synthesize(task(name)), audit=True)
            self.assertIsNotNone(solver.solve(FIX / file))
        s = dict(task("signed"), ratio=4)
        solver = TableSolver(synthesize(s))
        with self.assertRaisesRegex(ValueError, "ratio"):
            solver.solve(FIX / "signed/example.gates")
        with self.assertRaisesRegex(ValueError, "ratio"):
            solver.solve({"n": 1, "rows": [["or", [1], {"weight": 1}], ["and", [1], {"weight": 3}]]})

    def test_dominance_with_prices_and_negation(self):
        spec = task("binary")
        spec["functions"]["pair"]["where"] = [
            [["$a"], "<=", ["$b"]],
            [["$a"], "<=", ["$c"]],
            [["$b"], "<=", ["$d"]],
            [["$c"], "<=", ["$d"]],
        ]
        doc = synthesize(spec)
        self.assertEqual(verify(doc)["backend"], "dominance")
        data = {"n": 2, "rows": [["pair", [1, 2], {"$a": 1, "$b": 2, "$c": 2, "$d": 10}]]}
        self.assertEqual(TableSolver(doc).solve(data), {"true": [], "cost": 1})
        doc["policy"]["coverage"]["cases"][1] = 1
        with self.assertRaises(ValueError):
            verify(doc)
        spec["variable_cost"] = [1, 0]
        self.assertEqual(verify(synthesize(spec, "dominance"))["status"], "incomplete")
        spec["variable_cost"] = [0, 0]
        spec["functions"]["pair"]["negated"] = True
        self.assertEqual(verify(synthesize(spec, "dominance"))["status"], "incomplete")

    def test_nae(self):
        doc = synthesize(task("nae"))
        self.assertEqual(verify(doc)["backend"], "support")
        solver = TableSolver(doc)
        check_solution(self, solver, sample("nae"))
        # Every assignment to the triple or its complement is forbidden.
        rows = [["different", [1, 2 * b, 3 * c]] for b, c in product((-1, 1), repeat=2)]
        self.assertIsNone(solver.solve({"n": 3, "rows": rows}))

    def test_support(self):
        spec = task("weighted-minones")
        doc = synthesize(spec)
        report = verify(doc)
        self.assertEqual((report["backend"], report["parameter"]), ("support", "n"))
        self.assertLess(price(report["q"]), price("184/100"))
        solver = TableSolver(doc)
        data = sample("weighted-minones")
        self.assertEqual(solver.solve(data), {"true": [2, 3], "cost": "5/2"})
        self.assertIsNone(solver.solve(data, 2))
        data["rows"].append(["clause", []])
        self.assertIsNone(solver.solve(data))
        self.assertEqual(verify(envelope(task("max-cut"), None))["q"], "2")

    def test_dense_graph_and_components(self):
        spec = task("max-cut")
        doc = synthesize(spec)
        report = verify(doc)
        self.assertEqual(report["backend"], "eliminate")
        self.assertNotEqual(report["parameter"], "n")
        self.assertLess(price(report["q"]), price("127/100"))
        solver = TableSolver(doc)
        data = {"n": 4, "rows": [["edge", list(p)] for p in combinations(range(1, 5), 2)]}
        check_solution(self, solver, data)
        self.assertEqual(solver.stats["branch"], 1)
        self.assertGreater(solver.stats["project"], 0)
        data = {
            "n": 120,
            "rows": [
                ["edge", [i + x, i + y]] for i in range(0, 120, 4) for x, y in combinations(range(1, 5), 2)
            ],
        }
        self.assertEqual(solver.solve(data)["cost"], 60)
        self.assertEqual(solver.stats["components"], 30)
        self.assertEqual(solver.stats["branch"], 30)

    def test_unbounded_gates_aliases_and_isolated_variables(self):
        spec = task("mixed")
        spec["functions"]["both"] = {"op": "and", "arity": [0, None], "cost": 3, "negated": True}
        solver = TableSolver(synthesize(spec))
        data = {"n": 80, "rows": [["clause", list(range(1, 81))], ["clause", [1, -1]], ["both", [2, 2, -2]]]}
        self.assertEqual(solver.solve(data)["cost"], 4)
        self.assertEqual(solver.stats["branch"], 0)
        data["rows"].extend([["both", [1, 2, -3, 4, 5]], ["clause", [1, 3, -4]]])
        self.assertEqual(solver.solve(data)["cost"], 7)
        self.assertGreater(solver.stats["branch"], 0)
        self.assertEqual(solver.solve({"n": 0, "rows": []}), {"true": [], "cost": 0})

    def test_random_asymmetric_tables(self):
        rng = Random(2601)
        for i in range(50):
            k = rng.randint(1, 4)
            terms = [None, "5/3"] if i % 2 else [None, 0, "1/2", 4]
            t = {"".join(bits): rng.choice(terms) for bits in product("01", repeat=k)}
            spec = {
                "format": "boolean-task-1",
                "name": "unregistered",
                "variable_cost": ["$x", 1],
                "functions": {"f": {"negated": True, "table": t}},
            }
            data = {
                "n": 6,
                "variables": [{"$x": rng.choice([0, 2, None])} for _ in range(6)],
                "rows": [
                    ["f", [v * rng.choice([-1, 1]) for v in rng.sample(range(1, 7), k)]] for _ in range(7)
                ],
            }
            for strategy in ("auto", "eliminate"):
                with self.subTest(i=i, strategy=strategy):
                    check_solution(self, TableSolver(synthesize(spec, strategy)), data)

    def test_corrupt_policies(self):
        for name in ("max-cut", "weighted-minones", "binary"):
            doc = synthesize(task(name))
            for change in [
                lambda p: p["domain"].clear(),
                lambda p: p["coverage"].update(q=True),
                lambda p: p["coverage"].update(parameter="k"),
                lambda p: p["coverage"]["cases"].pop(),
                lambda p: p["coverage"].update(partition="arbitrary"),
            ]:
                bad = deepcopy(doc)
                change(bad["policy"])
                with self.assertRaises(ValueError):
                    verify(bad)
            if name != "binary":
                for edit in [{"q": 1}, {"q": 2}]:
                    bad = deepcopy(doc)
                    bad["policy"]["coverage"].update(edit)
                    with self.assertRaises(ValueError):
                        verify(bad)
                doc["policy"]["coverage"]["cases"][-1]["drops"][-1] += 1
                with self.assertRaises(ValueError):
                    verify(doc)
        for strategy in ("support", "cut"):
            doc = synthesize(task("max-cut"), strategy)
            self.assertEqual(verify(doc)["status"], "incomplete")
            with self.assertRaises(ValueError):
                TableSolver(doc)
            doc["policy"]["coverage"] = {}
            with self.assertRaises(ValueError):
                verify(doc)


class Chains(unittest.TestCase):
    def test_lift_and_corruption(self):
        a, b = side("minones", "before"), side("mixed", "charged")
        c = projection(b, [1])
        d = projection(c, [])
        doc = chain([a, b, c, d], [[1, 2], [1], []])
        report = verify(doc, task=a["task"])
        self.assertEqual(report["answer"], {"cost": 1, "true": [3]})
        self.assertEqual((report["shift"], report["evaluations"]), (1, 22))
        for change in (
            lambda x: x["steps"][0].update(shift=1),
            lambda x: x["steps"][1].update(evaluations=3),
            lambda x: x["steps"][0].update(ports=[1, 1]),
            lambda x: x["states"][1]["instance"]["rows"][1][2].update(weight=0),
            lambda x: x["states"][2]["task"]["functions"]["boundary"]["table"].update({"1": 1}),
            lambda x: x["path"].__setitem__(1, [1]),
            lambda x: x["path"].__setitem__(0, []),
            lambda x: x.update(cost=True),
            lambda x: x.update(evaluations=23),
            lambda x: x.update(shift=0),
        ):
            bad = deepcopy(doc)
            change(bad)
            with self.assertRaises(ValueError):
                verify(bad)
        with self.assertRaises(ValueError):
            chain([a, side("minones", "after")], [[1, 2]])

    def test_infeasible_and_negative_shift(self):
        a = side("weighted-minones", "weighted-minones")
        b = projection(a, [3, 1])
        doc = chain([b, a], [[1, 3]])
        self.assertEqual(verify(doc)["shift"], "-5/2")
        a["instance"]["rows"].append(["clause", []])
        b = projection(a, [])
        self.assertIsNone(verify(chain([a, b], [[]]))["answer"])
        with self.assertRaises(ValueError):
            projection(a, [0])
        with self.assertRaises(ValueError):
            projection(a, [2, 2])

    def test_offline_cli(self):
        def run(*cmd, status=0):
            p = subprocess.run(
                [sys.executable, "-E", "-S", *cmd], cwd=ROOT, capture_output=True, text=True, check=False
            )
            self.assertEqual(p.returncode, status, p.stderr + p.stdout)
            return json.loads(p.stdout) if p.stdout else None

        with TemporaryDirectory() as directory:
            out = Path(directory) / "certificate"
            lib = Path(directory) / "library"
            spec = ROOT / "tasks/max-cut.json"
            data = FIX / "vcsp/triangle.json"
            run("-m", "vcsp", "rules", spec, "--out", lib)
            run("-m", "vcsp", "transfer-rules", lib, spec, "--out", out)
            run("verify_vcsp.py", out, "--task", spec)
            result = run("-m", "vcsp", "solve", spec, data, "--library", out, "--audit")
            self.assertEqual(result["cost"], 1)
            run("-m", "vcsp", "policy", spec, "--strategy", "cut", "--out", out, status=1)
            self.assertIn("open", run("verify_vcsp.py", out, status=1))
            run("-m", "vcsp", "solve", out, data, status=1)
            run("-m", "vcsp", "chain", spec, data, "--project", "1,2", "--project", "-", "--out", out)
            run("verify_vcsp.py", out, "--task", spec)
            self.assertEqual(run("-m", "vcsp", "solve", spec, data, "--prefix", out)["cost"], 1)
            run("-m", "vcsp", "solve", spec, FIX / "vcsp/after.json", "--prefix", out, status=1)
