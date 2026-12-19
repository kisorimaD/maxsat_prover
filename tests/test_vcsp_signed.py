"""Composition of local Signed rules, graph prefixes and a fresh OR policy."""

import unittest
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from tests.test_vcsp_extended import POINT
from vcsp.core import Factor, Formula, load_instance, rational
from vcsp.other import signed_policy
from vcsp.policy import weighted
from vcsp.runtime import Solver
from vcsp.signed import fit, group_shapes, select, stars
from verifier.vcsp.dispatch import verify
from verifier.vcsp.signed import enough, group_domain, split_domain


def instance(or_gates, and_gates, r=6):
    return Formula(
        "signed",
        tuple(Factor("or", tuple(c), 1) for c in or_gates)
        + tuple(Factor("and", tuple(c), r) for c in and_gates),
    )


class SignedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = weighted(point=POINT)
        cls.doc = signed_policy(6, residual=cls.base)
        cls.solver = Solver(cls.doc, audit=True, trace=[])

    def test_exact_roots_and_thresholds(self):
        for r, goal in [
            (0, 2),
            (1, "1.618033988750"),
            (3, "1.512876396865"),
            (5, "1.465571231877"),
            (6, "1.458695808304"),
            (20, "1.442355087281"),
            (100, "1.442249570308"),
            ("1/4", "1.856674883855"),
        ]:
            q = fit(r, False)
            self.assertEqual(q, rational(goal))
            self.assertTrue(all(enough(q, Fraction(r), q**i - i) for i in [1, 2, 3]))
            lower = q - Fraction(1, 10**12)
            self.assertFalse(all(enough(lower, Fraction(r), lower**i - i) for i in [1, 2, 3]))
        for r in (-1, 200, "1/101", "1/0"):
            self.assertRaises(ValueError, signed_policy, r)
        direct = signed_policy("1/4")
        self.assertEqual(verify(direct)["q"], str(fit("1/4", True)))
        self.assertRaises(
            ValueError,
            Solver(direct).solve,
            Formula("signed", (Factor("or", (1,), 5), Factor("and", (-1,), 1))),
        )
        self.assertEqual(verify(signed_policy(3, simple=True))["q"], str(fit(1, False)))
        self.assertRaises(ValueError, signed_policy, 3, simple=True, residual=self.base)

    def check_answer(self, f, kind, stat=None):
        self.assertEqual(select(self.doc, f)[0], kind)
        answer = self.solver.solve(f)
        self.assertEqual(f.value(set(answer["true"])), f.optimum()[0])
        self.assertGreater(self.solver.stats[kind], 0)
        if stat:
            self.assertGreater(self.solver.stats[stat], 0)

    def test_all_shapes_and_real_calls(self):
        for d in (3, 4):
            self.assertEqual(set(stars(d)), set(split_domain(d)))
        self.assertEqual(group_domain(), {heads: n for n, heads in group_shapes()})
        self.assertEqual(len(group_domain()), 23)
        for n, heads in group_shapes():
            f = instance(heads, [tuple(-x for x in range(1, n + 1))])
            if n == 3:
                self.check_answer(f, "group")
            else:
                self.check_answer(f, "compatible", "conditional-pins")
        self.check_answer(instance([[1], [1], [-1], [2], [3]], [[-1, 2, 3]]), "gate")
        self.check_answer(instance([[1], [1], [-1, 2], [-2]], [[-1, 3], [-3]]), "expose")
        self.check_answer(instance([[1], [1], [-1]], [[-1, 3], [-3]]), "compatible", "reserved")

    def test_complete_replay_and_weighted_leaf(self):
        f = load_instance("signed", Path(__file__).parent / "fixtures" / "vcsp" / "linked.gates")
        self.check_answer(f, "compatible", "weighted-leaves")
        self.assertEqual(self.solver.solve(f)["reward"], 210)
        self.assertGreater(self.solver.stats["weighted-calls"], self.solver.stats["weighted-leaves"])
        # A skip may pass the initial bound, then fail after cleaning.
        ring = [[1, 2], [2, 3], [3, 1], [-1], [-2], [-3]]
        self.check_answer(instance(ring, [[-5]]), "compatible", "credit-pruned")
        for size in (1, 2, 3, 4, 5):
            gates = [[x if i == x else -x for x in range(1, size + 1)] for i in range(1, size + 1)]
            self.check_answer(instance([], gates), "compatible", f"neighbourhood-{min(size, 4)}")
        p = signed_policy(3, residual=self.base)
        f = instance([[1], [1], [1], [-1]], [])
        self.assertEqual(select(p, f)[0], "split")
        self.assertEqual(select(self.doc, f)[0], "compatible")

    def test_degree_four_minority_units_are_not_discounted(self):
        # A K4 of majority pairs leaves four minority units at degree
        # four. The weighted unit counter gives no credit for any of them.
        from vcsp.measure import feature_vector, ratio
        from vcsp.widths import orientation, potential
        from verifier.vcsp.signed import check_widths

        names = list(range(1, 5))
        f = instance([[-x] for x in names] + list(combinations(names, 2)), [])
        self.check_answer(f, "compatible", "three-contacts")
        base = self.solver.residual.point
        old = feature_vector(f, base)
        self.assertEqual(old["low_units"], 0)
        # The entire initial weighted mass cannot be charged against
        # the sum of the unbiased hit probabilities (4/2+6*3/4).
        self.assertGreater(ratio(old, base) ** 2, self.solver.point["m"] ** 13)
        model = self.doc["widths"]
        self.assertEqual(potential(f, orientation(f), model), model["scale"] * 13 // 2)
        for field in ("atom", "contacts", "width", "scale"):
            altered = deepcopy(model)
            if field == "atom":
                altered["atom"] = "2"
            elif field == "scale":
                altered["scale"] *= 2
            else:
                altered[field][-1] = altered["scale"]
            self.assertRaises(
                ValueError,
                check_widths,
                altered,
                self.solver.point["m"],
                base["m"],
                base["m"] * base["degree3"] * base["low_units"],
            )

    def test_corruption(self):
        for key, value in [
            ("point", {"m": "1.45"}),
            ("ratio", 5),
            ("widths", {}),
            ("cut", 3),
            ("choice", ["skip-closed"]),
            ("conflict", [["satisfy", 0]]),
        ]:
            damaged = dict(self.doc)
            damaged[key] = value
            self.assertRaises(ValueError, verify, damaged)
        for update in (
            lambda p: p["cases"].pop(),
            lambda p: p["cases"][0]["actions"].pop(),
            lambda p: p["payment"]["groups"].pop(),
            lambda p: p["payment"]["paired"][0]["actions"].pop(),
            lambda p: p["residual"]["tree"]["phases"][-1]["tests"].pop(),
            lambda p: p["residual"]["point"].update(m="101/100"),
        ):
            damaged = deepcopy(self.doc)
            update(damaged)
            self.assertRaises(ValueError, verify, damaged)


if __name__ == "__main__":
    unittest.main()
