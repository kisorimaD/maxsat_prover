"""Independently replay global policy coverage and actual recursive effects."""

import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from random import Random

from vcsp.controls import obstruction, orders
from vcsp.core import INF, convert, load_instance, rational, read
from vcsp.envelope import occupied, scenarios
from vcsp.guards import extensions
from vcsp.library import bundle, entry
from vcsp.measure import delta, rank, ratio
from vcsp.other import minones_policy, signed_policy
from vcsp.policy import weighted
from vcsp.runtime import Solver
from vcsp.session import run_local
from vcsp.stars import alphabet
from vcsp.weighted import clean, select
from verifier.vcsp.bounds import classes, packing, possibilities
from verifier.vcsp.dispatch import verify
from verifier.vcsp.local import verify as local_check

ROOT = Path(__file__).resolve().parents[1]
CONFIG = ROOT / "experiments/vcsp"
FIX = ROOT / "tests/fixtures"
# Regression value only. Blind runs have no access to this file.
POINT = ["1.324717957245", "0.953337345908", "0.98238929207"]


class WeightedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = weighted(point=POINT)
        cls.solver = Solver(cls.policy, audit=True)

    def test_entire_domain(self):
        domain = classes()
        self.assertEqual(len(domain), 212)
        self.assertEqual(set(domain), set(alphabet()))
        self.assertEqual([packing(n) for n in range(8)], [occupied(n) for n in range(8)])
        report = verify(self.policy, "weighted")
        self.assertLessEqual(rational(report["maximum"]), 1)
        self.assertEqual(report["assumptions"], [])
        self.assertEqual(report["tests"] + report["terminal"], len(domain))
        self.assertEqual(report["pairs"], [228, 99])
        self.assertEqual(report["q"], str(rational(POINT[0])))
        self.assertEqual(report["side_effects"], 4498)
        # Compare the search envelope against independent unpruned effects,
        # including those that cannot be active at this particular price.
        for phase in self.policy["tree"]["phases"]:
            ctx = phase["cap"], phase["units"], phase["covered"]
            for node in phase["tests"]:
                star = tuple(node["star"])
                arms = tuple(map(tuple, node["pins"]))
                for i, side in enumerate(scenarios(star, ctx, arms)):
                    exact = possibilities(
                        star, domain[star], i == 0, len(arms[i]) > 1, *ctx, "low_units", True
                    )
                    self.assertTrue(set(side) <= exact)
                    self.assertTrue(
                        all(any(x[0] <= y[0] and x[1] >= y[1] and x[2] >= y[2] for y in side) for x in exact)
                    )
        self.assertIn(((1,), (-1, -2)), extensions(3, 1))
        self.assertNotIn(((1,), (-1, -2)), extensions(3, 2))

    def test_mutations(self):
        for corruption in (
            lambda p: p["tree"]["phases"][0].update(cap=5),
            lambda p: p["tree"]["phases"][0].update(covered=True),
            lambda p: p["tree"]["phases"][0].update(units=True),
            lambda p: p["tree"]["phases"][0]["tests"].pop(),
            lambda p: p["tree"]["phases"][0]["tests"][0]["worst"].pop(),
            lambda p: p["tree"]["phases"][0]["tests"][0].update(pins=[[1], [1]]),
            lambda p: p["tree"]["phases"][0]["tests"][0].update(worst=[[-20, 0, 0]] * 2),
            lambda p: p["tree"].update(terminal=[[3, 1, 0, 2, 1]]),
            lambda p: p["point"].update(m="13247/10000"),
            lambda p: p["point"].update(degree3="1/2"),
            lambda p: p["point"].update(pair4="1"),
            lambda p: p["projection"]["pattern"].update(weights=[1] * 3),
            lambda p: p.update(projection=None),
            lambda p: p["pairs"]["rules"].popitem(),
            lambda p: p.update(assumptions=[]),
        ):
            forged = deepcopy(self.policy)
            corruption(forged)
            with self.assertRaises((ValueError, KeyError)):
                verify(forged)

    def test_lower_bound_on_this_specific_tree(self):
        witness = obstruction(self.policy)
        result = verify(witness)
        self.assertEqual(result["scope"], "one-instance-fixed-policy")
        self.assertGreater(rational(result["price"]), 1)
        self.assertEqual(
            rational(result["accepted"]) - rational(result["excluded_through"]), Fraction(1, 10**12)
        )
        witness["states"][1][0] = witness["states"][1][1]
        self.assertRaises(ValueError, verify, witness)
        self.assertRaises(ValueError, verify, self.policy["projection"], "weighted")

    def test_change_only_prices(self):
        tree = self.policy["tree"]
        weaker = weighted(features=1, tree=tree, pairs=self.policy["pairs"])
        verify(weaker)
        self.assertEqual(
            [c["pins"] for p in tree["phases"] for c in p["tests"]],
            [c["pins"] for p in weaker["tree"]["phases"] for c in p["tests"]],
        )
        self.assertEqual(rational(weaker["point"]["m"]), rational("1.414213562374"))
        self.assertEqual(weaker["point"]["degree3"], "1")
        self.assertEqual(weaker["point"]["low_units"], "1")

    def test_star_changes_after_cleanup(self):
        from tests.vcsp_stress import optimum

        doc = self.policy
        for path in sorted((FIX / "priority").glob("attain*.wcnf")) + [FIX / "priority/mixed-g5.wcnf"]:
            f = load_instance("weighted", path)
            answer = self.solver.solve(f)
            self.assertEqual(answer["reward"], optimum("weighted", f.native()[1], max(f.variables)))
            self.assertEqual(f.value(set(answer["true"])), answer["penalty"])
        # Guard learns a port deletion on a triple. No m credit is
        # available when the affected variable still occurs four times.
        f = convert(
            "weighted",
            [
                (r, i + 1)
                for i, r in enumerate(
                    [[1, 2, 3], [1, 2, 4], [-1, 2, -3], [-2, 4], [-2, -4], [-3, 4], [3, -4]]
                )
            ],
        )
        g, _ = clean(f, audit=True)
        kind, calls, _ = select(g, doc["tree"], doc["pairs"], doc["projection"])
        self.assertEqual(kind, "remove")
        child = calls[0][0]
        self.assertLess(rank(child), rank(g))
        self.assertEqual(len(child.factors), len(g.factors))
        self.assertLessEqual(ratio(delta(g, child, doc["point"]), doc["point"]), 1)
        self.assertEqual(self.solver.solve(f)["penalty"], f.optimum()[0])

    def test_three_degree_five_tests(self):
        from verifier.v3.marked import selection

        control, cases = orders()
        self.assertEqual(len(cases), 6)
        selection(control)
        control["order"].reverse()
        self.assertRaises(ValueError, selection, control)


class CrossProfileTests(unittest.TestCase):
    def test_random_optima_and_lift(self):
        rng = Random(247)
        for policy in [weighted(point=POINT), signed_policy(), signed_policy(3), minones_policy()]:
            solver = Solver(policy, audit=True)
            profile = policy["profile"]
            status = verify(policy, profile)
            self.assertEqual(status["assumptions"], [])
            for _ in range(44):
                rows = []
                for i in range(rng.randint(0, 14)):
                    args = [rng.choice([-1, 1]) * rng.randint(1, 5) for _ in range(rng.randrange(4))]
                    weight = rng.randint(1, 17)
                    if profile == "signed" and rng.randrange(2):
                        weight = -rng.randint(51, 101)
                    rows.append(args if profile == "minones" else (args, weight))
                f = convert(profile, rows)
                result = solver.solve(f)
                opt = f.optimum()[0]
                if opt == INF:
                    self.assertIsNone(result)
                else:
                    self.assertEqual(f.value(set(result["true"])), opt)
                    if profile == "minones" and opt:
                        self.assertIsNone(solver.solve(f, int(opt) - 1))
                        self.assertEqual(solver.solve(f, int(opt))["remaining"], 0)

    def test_other_policy_rejections(self):
        for p in [minones_policy(), signed_policy()]:
            self.assertEqual(verify(p)["scope"], "all-inputs")
            for c in p["cases"]:
                q = deepcopy(c)
                q["actions"].pop()
                self.assertRaises(ValueError, local_check, q)
            q = deepcopy(p)
            q["point"][next(iter(q["point"]))] = "3/2"
            self.assertRaises(ValueError, verify, q)
        policy = signed_policy(3)
        f = convert("signed", [([1], 3), ([-1], -8)])
        self.assertRaises(ValueError, Solver(policy).solve, f)
        policy["conflict"].pop()
        self.assertRaises(ValueError, verify, policy)
        solver = Solver(minones_policy())
        self.assertRaises(ValueError, solver.solve, convert("minones", []), -1)

    def test_synthesized_coupled_action_in_existing_input(self):
        result = run_local(read(CONFIG / "coupled.json"))
        lib = bundle([entry("joint", result["rule"])])
        f = load_instance("minones", FIX / "minones/coupled.cnf")
        solver = Solver(minones_policy(single=True), library=[lib], audit=True)
        self.assertIsNone(solver.solve(f, 2))
        answer = solver.solve(f, 3)
        self.assertEqual(len(answer["true"]), 3)
        self.assertEqual(solver.stats["library-joint"], 1)
        self.assertEqual(f.value(set(answer["true"])), 3)

    def test_conflict_family_and_pure_witness(self):
        from vcsp.hard import configurations
        from verifier.vcsp.other import hard_domain

        doc = minones_policy(depth=0)
        self.assertEqual(set(configurations(False)), hard_domain("violated"))
        self.assertLess(rational(doc["point"]["k"]), Fraction(292, 100))
        solver = Solver(doc)
        base = [[1, 2, 3], [4, 5, 6], [7, 8, 9]]
        for clause in ([-1, -4, -7], [-1, -4, 6], [-1, -4, 9], [-1, 2, 3], [-1, 2, 5], [-1]):
            f = convert("minones", base + [clause])
            self.assertEqual(len(solver.solve(f)["true"]), f.optimum()[0])
            self.assertGreaterEqual(solver.stats["violated"], 1)
            self.assertIsNone(solver.solve(f, 2))
        self.assertIsNone(solver.solve(convert("minones", base), 2))
        self.assertEqual(solver.stats["terminal"], 1)
        doc["cases"].pop()
        self.assertRaises(ValueError, verify, doc)


if __name__ == "__main__":
    unittest.main()
