"""A failed pointwise check becomes a counterexample only after concrete replay."""

import unittest
from copy import deepcopy
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from vcsp.core import INF, Factor, Formula, read
from vcsp.embedding import inspect, instantiate
from vcsp.explain import explain
from vcsp.library import unpack
from vcsp.pattern import RULE, action, template
from vcsp.refute import proposal, refute
from vcsp.session import Session
from verifier.vcsp.dispatch import verify
from verifier.vcsp.refute import minimum

CONFIG = Path(__file__).resolve().parents[1] / "experiments" / "vcsp"


def one(p, pin):
    return dict(format=RULE, pattern=p, actions=[action(p, [pin])])


class Refutation(unittest.TestCase):
    def assert_concrete(self, doc, expected):
        result = verify(doc)
        self.assertEqual(result["scope"], "counterexample")
        self.assertFalse(result["equivalent"])
        self.assertEqual((result["before"], result["after"]), expected)
        f = Formula.parse(doc["input"])
        original = f.optimum()[0]
        self.assertEqual(original, INF if expected[0] is None else expected[0])
        if original != INF:
            self.assertEqual(f.value(result["parent_true"]), original)
        for a, record in zip(doc["rule"]["actions"], result["branches"], strict=True):
            g = instantiate(f, doc["rule"]["pattern"], a, doc["match"], doc["outside"])
            value = g.optimum()[0]
            self.assertEqual(value, INF if record["value"] is None else record["value"])
            if value != INF:
                self.assertEqual(g.value(record["true"]), value)
        self.assertRaises(ValueError, verify, doc, f.profile)
        self.assertRaises(ValueError, unpack, doc)

    def test_incomplete_split_then_completed(self):
        with TemporaryDirectory() as folder:
            out = Path(folder) / "negative.json"
            draft = Path(folder) / "unfinished.json"
            s = Session()
            s.execute(f"config {CONFIG / 'open.json'}")
            s.execute("expose 3 2")
            s.execute("outside -2")
            s.execute("branch 1")
            s.execute("store split")
            s.execute(f"save {draft}")
            report = s.execute(f"refute {out}")
            self.assertEqual(report["removed_units"], 4)
            self.assertEqual((report["boundary"]["before"], report["boundary"]["after"]), (3, 5))
            doc = read(out)
            self.assert_concrete(doc, (0, 1))
            self.assertEqual(refute(*proposal(read(draft), "split"))[0], doc)
            self.assertRaises(ValueError, proposal, read(draft), "other")
            f = Formula.parse(doc["input"])
            self.assertEqual(len(f.factors), 6)
            self.assertEqual({c.cost for c in f.factors}, {1})
            _, tails = inspect(f, doc["rule"]["pattern"], doc["match"], [-2])
            self.assertEqual(len(set(tails.values())), 4)
            self.assertTrue(all(tails.values()))
            self.assertIn("опровергнуто", explain(doc))
            self.assertNotIn("равен исходному минимуму", explain(doc))
            s.execute("extend 2")
            doc["rule"] = s.rule
            self.assertRaisesRegex(ValueError, "same optimum", verify, doc)
            self.assertRaisesRegex(ValueError, "preserves", refute, s.rule)

    def test_shared_tail_and_nonuniform_weights(self):
        p = template("weighted", [["or", [1], "d"], ["or", [-1], "d"]], [1], widths=dict(d=[1, 2]))
        doc, _ = refute(*proposal(one(p, 1)))
        self.assert_concrete(doc, (1, 3))
        for change in (
            lambda d: d["input"].update(offset=1),
            lambda d: d["input"].update(ceiling=7),
            lambda d: d["match"].update(positions=[0, 0]),
            lambda d: d["input"]["factors"][0][1].append(3),
            lambda d: d["input"]["factors"][0][1].append(1),
            lambda d: d.update(outside=[-1]),
            lambda d: d.update(before=1000),
        ):
            broken = deepcopy(doc)
            change(broken)
            self.assertRaises(ValueError, verify, broken)

    def test_fixed_layer_and_signed_gate(self):
        signed = read(CONFIG / "mixed.json")["pattern"]
        doc, _ = refute(one(signed, 1))
        self.assert_concrete(doc, (0, 2))
        self.assertEqual(doc["input"]["factors"][1][0], "and")
        fixed = template("weighted", [["or", [1], None], ["or", [-1], None]], [1], weights=[2, 8])
        doc, _ = refute(one(fixed, 1))
        self.assert_concrete(doc, (2, 8))
        public = template("weighted", [["or", [7], None]], [], weights="layer")
        doc, _ = refute(one(public, -7))
        self.assert_concrete(doc, (0, 1))

    def test_budget_and_infeasibility_in_either_direction(self):
        hard = template("minones", [["or", [1, 2], "a"]], [1], widths={"a": [1, 1]})
        doc, _ = refute(one(hard, 1))
        self.assert_concrete(doc, (0, 1))
        hard = template("minones", [["or", [1], None]], [1])
        doc, _ = refute(one(hard, -1))
        self.assert_concrete(doc, (1, None))
        hard = template("minones", [["or", [], None]], [])
        doc, _ = refute(dict(format=RULE, pattern=hard, actions=[action(hard, keep=[])]))
        self.assert_concrete(doc, (None, 0))

    def test_unrealized_guards_are_not_refuted(self):
        p = template("weighted", [["or", [-1], None]], [1])
        rule = one(p, 1)
        test = dict(pattern=p, bind=[[1, 1]], outside=[], exists=True)
        doc, _ = refute(rule, tests=[test])
        self.assert_concrete(doc, (0, 1))
        test["exists"] = False
        self.assertRaisesRegex(ValueError, "precondition", verify, doc)
        pending, report = refute(rule, tests=[test])
        self.assertIn("open", report)
        self.assertEqual(verify(pending)["status"], "incomplete")
        large = template("weighted", [["or", [-1], "d"]], [1], widths={"d": [100, None]})
        pending, report = refute(one(large, 1))
        self.assertIn("concrete exhaustive", report["open"])
        self.assertEqual(verify(pending)["status"], "incomplete")
        s = Session()
        s.execute(f"config {CONFIG / 'minority.json'}")
        s.execute("branch 1")
        s.execute("assume custom")
        self.assertRaisesRegex(ValueError, "assumptions", s.execute, "refute unopened.json")

    def test_independent_gate_evaluator(self):
        rng = Random(107)
        for profile in ("weighted", "signed", "minones"):
            for _ in range(90):
                gates = []
                for _ in range(rng.randrange(9)):
                    args = [rng.choice((-3, -2, -1, 1, 2, 3)) for _ in range(rng.randrange(4))]
                    op = "and" if profile == "signed" and rng.randrange(2) else "or"
                    gates.append(Factor(op, args, INF if profile == "minones" else rng.randrange(1, 100)))
                f = Formula(profile, tuple(gates), rng.choice((0, 5, INF)))
                actual, choice = minimum(f)
                self.assertEqual(actual, f.optimum()[0])
                if actual != INF:
                    self.assertEqual(actual, f.value(choice))
