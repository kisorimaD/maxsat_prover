"""Uniform signed covers on the Min-Ones frontier."""

import unittest
from copy import deepcopy
from fractions import Fraction
from itertools import product
from pathlib import Path

from vcsp.conflicts import feasible, profiles
from vcsp.core import convert, load_instance, rational
from vcsp.hard import alternatives, policy
from vcsp.runtime import Solver
from verifier.vcsp.dispatch import verify
from verifier.vcsp.local import verify as check_local

FIX = Path(__file__).resolve().parent / "fixtures" / "vcsp"


class ConflictTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = policy()
        cls.base = rational(cls.doc["point"]["k"])

    def test_depth_and_fixed_point(self):
        doc, q = self.doc, self.base
        result = verify(doc, "minones")
        self.assertIsNone(result["depth"])
        self.assertEqual(result["classes"], 19)
        self.assertEqual(rational(result["credit"]), 2 / q)
        self.assertEqual(rational(result["trial_factor"]), 2 / q + 2 / q**2)
        self.assertEqual(q, Fraction(2732050807569, 10**12))
        self.assertLessEqual(2 * q + 2, q**2)
        below = q - Fraction(1, 10**12)
        self.assertGreater(2 * below + 2, below**2)

        costs = profiles(doc["cases"])
        for d, units in enumerate(
            [2919639565840, 2829116230332, 2797552389098, 2781483924290, 2771747371116, 2765215629624], 1
        ):
            bound = Fraction(units, 10**12)
            self.assertIsNone(feasible(bound - Fraction(1, 10**12), costs, d))
            finite = dict(doc, point={"k": str(bound)}, depth=d, credit=str(feasible(bound, costs, d)))
            self.assertEqual(verify(finite, "minones")["depth"], d)
        forced = policy(depth=4)
        self.assertEqual(rational(forced["point"]["k"]), Fraction(278148392429, 10**11))
        self.assertEqual(verify(forced)["depth"], 4)

    def test_reject_ungrounded_credit_and_pins(self):
        for key, value in [
            ("depth", 0),
            ("depth", True),
            ("depth", 1),
            ("depth", 7),
            ("point", {"k": "2732050807568/1000000000000"}),
            ("credit", "0"),
            ("credit", "2/3"),
            ("credit", "1"),
            ("observations", "violated"),
        ]:
            altered = dict(self.doc)
            altered[key] = value
            self.assertRaises(ValueError, verify, altered)
        for pin in ([1, -2], [-1, 2, 3], [-1, 2, -4, 5], [-1, 2, 5]):
            # A redundant cube preserves every feasible assignment.
            # Its form can still invalidate a trial update.
            altered = deepcopy(self.doc)
            rule = altered["cases"][-1]
            rule["actions"].append(dict(rule["actions"][0], pin=list(pin)))
            check_local(rule)
            self.assertRaisesRegex(ValueError, "representative|negative pin", verify, altered)

    def test_positive_can_be_the_incident_literal(self):
        f = load_instance("minones", FIX / "conflicts.cnf")
        kind, calls = alternatives(self.doc, f)
        self.assertEqual(kind, "conflicts")
        self.assertEqual(calls.counts, {2: 1, 3: 6})
        self.assertEqual(len(list(calls)), 7)
        self.assertEqual(calls.price(self.base), self.base**-2 + 6 * self.base**-3)
        self.assertIn((-4, -1, 2, 5, 8), list(calls))
        self.assertIn((1, 7), list(calls))
        # Verify the union of signed subcubes on all target assignments,
        # including those with several true names in the same triple.
        for mask in range(256):
            on = {v for v in range(1, 9) if mask >> (v - 1) & 1}
            if f.value(on) == len(on):
                self.assertTrue(any(all((abs(x) in on) == (x > 0) for x in pins) for pins in calls))
        solver = Solver(self.doc, audit=True)
        self.assertEqual(solver.solve(f)["ones"], 3)
        self.assertEqual(solver.stats["conflicts"], 1)
        self.assertIsNone(solver.solve(f, 2))
        self.assertIsNone(solver.solve(f, 1))
        self.assertEqual(solver.stats["trial-nodes"], 0)

    def test_terminal_restart_and_no_exit(self):
        blocks = [(1, 2, 3), (4, 5, 6), (7, 8, 9)]
        clauses = [tuple(-x for x in t) for t in product(*blocks)]
        solver = Solver(self.doc, audit=True)
        f = convert("minones", blocks + clauses[:-1])
        self.assertEqual(solver.solve(f, 3)["true"], [3, 6, 9])
        self.assertGreater(solver.stats["trial-nodes"], 1)
        self.assertEqual(solver.stats["trial-restarts"], 1)
        self.assertEqual(solver.stats["calls"], 1)
        unsat = convert("minones", blocks + clauses)
        self.assertIsNone(solver.solve(unsat))
        self.assertEqual(solver.stats["calls"], 1)
        self.assertEqual(solver.stats["conflicts"], 1)
        # With one level the same proof acts as a six-way branch.
        finite = policy(depth=1)
        kind, calls = alternatives(finite, f)
        self.assertEqual((kind, calls.counts), ("conflicts", {1: 2, 2: 2, 3: 2}))
        self.assertEqual(Solver(finite, audit=True).solve(f)["ones"], 3)

    def test_trial_never_imposes_unproved_zeroes(self):
        # Both 1 and 2 have to be true. One representative is impossible.
        f = convert("minones", [(1, 2, 3), (-1, 2), (-2, 1), (-3, 1)])
        solver = Solver(self.doc, audit=True)
        self.assertEqual(solver.solve(f)["true"], [1, 2])
        self.assertIsNone(solver.solve(f, 1))


if __name__ == "__main__":
    unittest.main()
