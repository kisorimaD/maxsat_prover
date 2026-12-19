"""Conditional open rewrites, joint search and concrete reuse on unrelated tails."""

import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from random import Random

from vcsp.core import Formula, convert, load_instance, read
from vcsp.embedding import inspect, instantiate
from vcsp.explain import explain
from vcsp.facts import certificate
from vcsp.library import apply_tree, bundle, compose, entry, projection
from vcsp.mine import mine
from vcsp.pattern import RULE, action, template
from vcsp.refine import refine
from vcsp.session import Session
from vcsp.tune import tune
from vcsp.windows import window
from verifier.vcsp.dispatch import verify
from verifier.vcsp.local import check_syntax, cost_rows, project

ROOT = Path(__file__).resolve().parents[1]
CONFIG = ROOT / "experiments/vcsp/branches.json"
DIRTY = ROOT / "tests/fixtures/vcsp/dirty.wcnf"


def pins(p):
    return dict(format=RULE, pattern=p, actions=[action(p, [x]) for x in (1, -1)])


class Conditional(unittest.TestCase):
    def test_support_optimization_against_direct_projection(self):
        rng = Random(865)
        for _ in range(60):
            rows = [
                ["or", [rng.choice([i, -i]) for i in rng.sample([1, 2, 3], rng.randrange(4))], tag]
                for tag in ("a", "b", "a", None, "z", "c")
            ]
            rows[0][1] = [1, 2]
            p = template("weighted", rows, [1], widths=dict(a=[0, None], b=[1, 4], c=[0, None], z=[0, 0]))
            order = list(range(6))
            rng.shuffle(order)
            # A selector, shared tag, discarded slot, fixed empty tail
            # and both private and public signs are all possible here.
            edits = [
                action(
                    p,
                    [rng.choice((1, -1, 2, -2))],
                    keep=order[4:5],
                    emit=[
                        ["or", [4], order[:2]],
                        ["or", [-4], order[2:4]],
                    ],
                ),
                action(p, keep=[], emit=[["or", [], order[:3]], ["or", [1], order[3:]]]),
            ]
            self.assertTrue(check_syntax(p, edits))
            for xs, flags, actual in cost_rows(p, [None, *edits]):
                self.assertEqual(actual, [project(p, a, xs, flags) for a in [None, *edits]])
            edits[0]["emit"][0][2].append(order[3])
            self.assertRaises(ValueError, check_syntax, p, edits)

    def test_redundant_arm_must_preserve_its_own_cost(self):
        p = template(
            "weighted", [["or", [1], "a"], ["or", [-1], "b"]], [1], widths={"a": [0, None], "b": [0, None]}
        )
        rule = pins(p)
        yes, no = rule["actions"]
        expensive = action(p, [-1], keep=[0], emit=[["or", [], [1]]])
        # Adding a more expensive, redundant alternative preserves the cover.
        # It is not a valid refinement of the same original negative arm.
        rule["actions"].append(expensive)
        self.assertTrue(verify(rule)["equivalent"])
        paths = [[yes], [no], [no, expensive]]
        with self.assertRaisesRegex(ValueError, "individual arm"):
            verify(bundle([entry("trick", rule, derivation=paths)]))

    def test_other_profiles_and_budget_exhaustion(self):
        signed = template(
            "signed",
            [["or", [1, 2], "a"], ["or", [-1, 2], "b"], ["or", [-2], "c"], ["and", [1], "d"]],
            [1, 2],
            widths={x: [0, None] for x in "abcd"},
        )
        hard = template(
            "minones",
            [["or", [1, 2], "a"], ["or", [-1, 2], "b"], ["or", [-3], "c"]],
            [1, 3],
            widths={x: [0, 1] for x in "abc"},
        )
        for p in (signed, hard):
            rule, paths, report = refine(pins(p), "13/10", depth=1)
            self.assertEqual(report["edits"], [1, 1])
            self.assertEqual(verify(bundle([entry("open", rule, derivation=paths)]))["status"], "verified")
            self.assertEqual(
                [a["keep"] for a in rule["actions"]], [[0, 3], [1, 3]] if p is signed else [[0, 1], [0, 1]]
            )
            _, _, limited = refine(pins(p), "13/10", depth=2, limit=1)
            self.assertEqual(limited["truncated"], 2)

    def test_interactive_selection_preserves_the_derivation(self):
        s = Session()
        s.execute(f"config {CONFIG}")
        s.execute("branch 1 | -1")
        self.assertEqual(s.execute("refine 2 2000")["edits"], [2, 2])
        self.assertEqual(s.execute("store split")["status"], "verified")
        self.assertEqual(len(s.execute("select split")["derivation"]), 2)
        self.assertEqual(s.execute("price 13/10")["sum"], "23000/28561")
        s.execute("branch 1")
        self.assertRaises(ValueError, s.execute, "refine 1")


class Mining(unittest.TestCase):
    def test_patch_hints_are_reproved_on_a_larger_boundary(self):
        f = load_instance("weighted", DIRTY.parent / "chain.wcnf")
        trace, _ = certificate(f, [1], slots=2, private=1)
        doc, report = mine(trace, q="13/10")
        self.assertIn("Потеря ≤ 2", explain(trace))
        self.assertEqual(report["attempts"][0]["private"], [1, 3, 4])
        self.assertEqual(doc["point"], dict(m="13/10"))
        p = doc["library"]["entries"][0]["rule"]["pattern"]
        self.assertEqual(p["weights"], "*")
        self.assertEqual(len(p["tails"]), len(p["rows"]))
        self.assertEqual(set(map(tuple, p["tails"].values())), {(0, None)})
        # An admissible local identity can still be too expensive.
        self.assertFalse(verify(doc)["rules"]["trace-1"]["improves"])
        trace["steps"][0]["private"] = [5]
        self.assertRaises(ValueError, mine, trace)

    def test_window_pins_and_both_other_profiles(self):
        f = load_instance("minones", DIRTY.parent / "chain.cnf")
        d = bundle([projection("one", "minones", window((1, 1), (1, 2)))])
        trace, _ = compose(f, d, {"m": 2}, depth=3)
        self.assertRaises(ValueError, mine, trace)
        doc, report = mine(trace, q=3)
        self.assertEqual(doc["point"], dict(k="3"))
        self.assertEqual(verify(doc)["profile"], "minones")
        self.assertTrue(report["attempts"][0]["private"])
        f = convert("signed", [([1, 2], 3), ([-1, 3], 2), ([1, -2], -9)])
        t, _ = certificate(f, [1], point={"m": 2}, probes=[], steps=0)
        doc, _ = mine(t)
        self.assertEqual(verify(doc)["profile"], "signed")
        self.assertEqual(doc["library"]["entries"][0]["rule"]["pattern"]["rows"][-1][0], "and")

    def test_missing_private_hint_stays_open(self):
        f = convert("weighted", [([1, 2], 1)])
        t, _ = certificate(f, probes=[], steps=0)
        doc, report = mine(t)
        self.assertIn("open", report["attempts"][0])
        self.assertEqual(verify(doc)["status"], "incomplete")


class Joint(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cfg = read(CONFIG)
        cls.doc, cls.report = tune(cls.cfg, depth=2, limit=2000)

    def test_cover_depends_on_lookahead(self):
        result = verify(self.doc)
        self.assertEqual(result["scope"], "implication")
        self.assertEqual(result["rules"]["cover"]["price"], "23000/28561")
        self.assertEqual(self.report["refinement"]["seeds"], 10)
        self.assertEqual(self.report["refinement"]["edits"], [2, 2])
        self.assertEqual(self.report["refinement"]["truncated"], 0)
        self.assertEqual(self.report["obligations"], 19)
        for d, expected in enumerate(("230/169", "2300/2197")):
            control, _ = tune(self.cfg, depth=d, limit=2000, maximum=0)
            self.assertEqual(verify(control)["rules"]["cover"]["price"], expected)
            self.assertGreater(Fraction(expected), 1)

    def test_nonempty_tails_changing_names_signs_weights_and_context(self):
        f = load_instance("weighted", DIRTY)
        proof, stats = compose(f, self.doc, self.doc["point"], depth=1)
        self.assertEqual((stats["explored"], stats["truncated"]), (4, False))
        self.assertEqual(verify(proof)["price"], "23000/28561")
        match = proof["tree"]["match"]
        rule = self.doc["library"]["entries"][-1]["rule"]
        binding, tails = inspect(f, rule["pattern"], match)
        self.assertEqual(binding[1], -8)
        self.assertTrue(all(tails.values()))
        results = []
        for a in rule["actions"]:
            g = instantiate(f, rule["pattern"], a, match)
            results.append((len(g.factors), g.optimum()[0]))
        self.assertEqual(sorted(results), [(13, 45), (14, 40)])
        value, ones = apply_tree(proof, Formula.optimum)
        self.assertEqual((value, f.value(ones), f.optimum()[0]), (40, 40, 40))

    def test_bad_history_or_charges(self):
        for damage in (
            lambda path: path.pop(),
            lambda path: path[0].pop(1),
            lambda path: path[0][1].update(pin=[-path[0][0]["pin"][0]]),
            lambda path: path[1].reverse(),
            lambda path: path[1][1]["emit"][0][2].pop(),
        ):
            doc = deepcopy(self.doc["library"])
            damage(doc["entries"][-1]["derivation"])
            self.assertRaises(ValueError, verify, doc)
        bad = deepcopy(self.doc)
        bad["steps"][0]["arms"][0]["claim"]["m"] -= 1
        self.assertRaises(ValueError, verify, bad)

    def test_statement_is_derived_after_replay(self):
        desc = explain(self.doc, "cover")
        self.assertIn("Ширина 0…∞", desc)
        self.assertIn("min(w3, w4)", desc)
        self.assertIn("Δm ≤ -4", desc)
        self.assertIn("Δm ≤ -3", desc)
        self.assertIn("23000/28561 < 1", desc)
        self.assertRaises(ValueError, explain, self.doc, "missing")
        bad = deepcopy(self.doc)
        bad["steps"][0]["arms"][0]["claim"]["price"] = "0"
        self.assertRaises(ValueError, explain, bad)


if __name__ == "__main__":
    unittest.main()
