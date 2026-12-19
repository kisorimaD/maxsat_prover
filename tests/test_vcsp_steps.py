"""Projection calculus and low-level support accounting."""

import unittest
from copy import deepcopy
from pathlib import Path
from random import Random

from vcsp.core import (
    PROFILES,
    Factor,
    Formula,
    assignments,
    convert,
    load_instance,
)
from vcsp.facts import certificate, derive, find_union, injection
from vcsp.measure import delta, ratio
from vcsp.reduce import apply, lift, patch, project, reduce
from verifier.vcsp.steps import check_flow, check_patch, replay, supports

ROOT = Path(__file__).resolve().parents[1]
VARIABLES = ["variable", 1, None]


class AccountingTests(unittest.TestCase):
    def setUp(self):
        self.f = load_instance("weighted", ROOT / "tests/fixtures/vcsp/chain.wcnf")
        self.doc, _ = certificate(self.f, [1], slots=2, private=1)

    def test_chain_no_named_reductions(self):
        result = replay(self.doc)
        (effect,) = result["effects"]
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["steps"], 2)
        self.assertEqual(result["ratio"], "1/4")
        self.assertEqual(effect["decrease"], 4)
        self.assertEqual(effect["immediate"], 2)
        self.assertEqual(effect["bound"], 2)
        self.assertEqual(effect["missing"], [3, 4])
        self.assertEqual(effect["cases"], [[2, 0, 2], [3, 1, 1], [4, 1, 0]])
        self.assertEqual(effect["origins"][-1], [5, 6, 8])
        grid = supports(self.f, VARIABLES)
        self.assertIsNone(find_union(grid, 2, 4))
        self.assertIsNotNone(find_union(grid, 2, 5))
        self.assertEqual(len(injection(grid)), 6)
        self.assertEqual(Formula.parse(self.doc["output"]).optimum()[0], self.f.restrict([1]).optimum()[0])

    def test_tampering(self):
        for change in (
            lambda d: d["steps"][0].update(constant=1),
            lambda d: d["steps"][0].update(private=[2]),
            lambda d: d["steps"][0].update(take=[0, 0]),
            lambda d: d["steps"][0].update(witness=[1]),
            lambda d: d["facts"][0]["effect"]["origins"][0].append(5),
            lambda d: d["facts"][0]["effect"]["cases"].pop(),
            lambda d: d["facts"][0]["effect"]["retired"].append(5),
            lambda d: d["facts"][0].update(injection=[1] * 6),
            lambda d: d["facts"][0].update(rate=0),
            lambda d: d["facts"][0].update(state="unrelated"),
            lambda d: d["facts"][0]["absence"].append([2, 5]),
            lambda d: d["facts"].pop(),
            lambda d: d["segments"].pop(),
            lambda d: d.update(point={"m": "1/2"}),
            lambda d: d["output"].update(offset=1),
        ):
            forged = deepcopy(self.doc)
            change(forged)
            with self.assertRaises(ValueError):
                replay(forged)
        self.assertRaises(ValueError, replay, self.doc, source=self.f.restrict([2]))

    def test_later_retirement_cannot_pay_for_a_live_join(self):
        f = convert("weighted", [([1, 2], 1), ([-1, 3], 1), ([3, 4], 1), ([-4], 1)])
        join = next(project(f, [0, 1], [1]))
        g = check_patch(f, join)
        deletion = patch([2], [2], 0, witness=[2])
        h = check_patch(g, deletion)
        steps = [join, deletion]
        data, _ = derive(f, [], steps, VARIABLES)
        states = [f, f, g, h]
        result = check_flow(states, [], steps, data)
        self.assertEqual(result["retired"], [0, 1])
        self.assertEqual(result["cases"][-1], [2, 2, 0])
        self.assertEqual(result["origins"], [[2], [3]])
        data["effect"]["cases"][-1][-1] += 1
        self.assertRaises(ValueError, check_flow, states, [], steps, data)

    def test_incidence_is_an_independent_obligation(self):
        f = convert("weighted", [([1, 2], 3)])
        doc, _ = certificate(f)
        result = replay(doc)
        self.assertEqual(result["status"], "incomplete")
        self.assertEqual(result["semantic"], "verified")
        self.assertIn("distinct", result["open"][0]["reason"])
        self.assertEqual(replay(certificate(f, probes=[])[0])["effects"], [])
        # Signed incidence tracks twice as many labels when both signs occur.
        doc, _ = certificate(self.f, [1], probes=[VARIABLES, ["literal", 1, None]], slots=2, private=1)
        result = replay(doc)
        self.assertEqual(len(result["open"]), 1)
        self.assertEqual(len(result["effects"]), 1)
        f = convert("weighted", [([1, 2], 1)] * 3)
        move = patch([0, 1, 2], [], 0, [Factor("or", (1, 2), 1), Factor("or", (1, 2), 2)])
        child = check_patch(f, move)
        self.assertEqual(child.optimum()[0], f.optimum()[0])
        proof, reason = derive(f, [], [move], VARIABLES)
        self.assertIsNone(proof)
        self.assertIn("destinations", reason)
        data, _ = derive(f, [], [], VARIABLES)
        self.assertRaises(ValueError, check_flow, [f, f, child], [], [move], data)

    def test_expensive_intermediate_state(self):
        f = convert("weighted", [(x, 1) for x in [(-3, -2), (-3, -1), (3, -2, -1), (2,), (3,), (-3, -1)]])
        point = {"m": "3/2", "degree3": "1/2"}
        self.assertFalse(reduce(f, point, slots=2, private=1, depth=1)[1])
        doc, _ = certificate(f, point=point, slots=2, private=1, depth=2, steps=2)
        self.assertEqual(doc["segments"], [2])
        self.assertEqual(replay(doc)["ratio"], "64/81")
        middle = apply(f, doc["steps"][0])
        self.assertGreater(ratio(delta(f, middle, point), point), 1)
        doc["segments"] = [1, 2]
        self.assertRaises(ValueError, replay, doc)


class ProjectionTests(unittest.TestCase):
    def test_bounded_dense_projection(self):
        f = convert("minones", [[1, 2], [-1, 3], [-2], [3, 4]])
        (choice,) = project(f, [0, 1], [1], tables=2)
        self.assertEqual(choice["put"][0][0], "table")
        self.assertRaises(ValueError, check_patch, f, choice)
        child = check_patch(f, choice, tables=2)
        self.assertEqual(f.optimum()[0], child.optimum()[0])
        self.assertEqual(f.value(lift(f, choice, child.optimum()[1])), child.optimum()[0])
        choice["put"][0][2][0] = 2
        self.assertRaises(ValueError, check_patch, f, choice, tables=2)

    def test_high_arity_boundary_is_grouped(self):
        f = convert("weighted", [([1] + list(range(2, 503)), 10), ([-1, -504], 12)])
        choice = next(project(f, [0, 1], [1]))
        g = check_patch(f, choice)
        self.assertEqual(len(g.factors[0].args), 502)
        self.assertEqual(g.factors[0].cost, 10)
        self.assertEqual(g.value({504}), 10)
        self.assertEqual(g.value({504, 37}), 0)
        choice["put"][0][1].remove(37)
        self.assertRaises(ValueError, check_patch, f, choice)

    def test_lift_on_all_small_boundaries(self):
        rng = Random(31)
        for profile in PROFILES:
            for _ in range(75):
                rows = []
                for i in range(3):
                    body = [rng.choice([1, -1])] + [rng.choice([2, -2, 3, 4, -4]) for _ in range(2)]
                    w = rng.randint(1, 5)
                    rows.append(
                        body
                        if profile == "minones"
                        else (body, -w if profile == "signed" and rng.randrange(2) else w)
                    )
                f = convert(profile, rows)
                for move in project(f, [0, 1, 2], [1], tables=3):
                    g = check_patch(f, move, tables=3)
                    for ports in assignments(f.variables - {1}):
                        cost = min(f.value(ports), f.value(ports | {1}))
                        actual = g.value(ports)
                        if profile == "minones":
                            actual += len(ports - g.variables)
                        self.assertEqual(cost, actual)
                        self.assertEqual(f.value(lift(f, move, ports)), actual)

    def test_mixed_and_not_pure(self):
        f = convert("signed", [([1], 3), ([-1, -2], -4), ([-2], 7)])
        doc, _ = certificate(f, probes=[], tables=2, depth=2)
        self.assertEqual(replay(doc)["status"], "verified")
        self.assertEqual(f.optimum()[0], Formula.parse(doc["output"]).optimum()[0])


class GeneralizationTests(unittest.TestCase):
    def setUp(self):
        from vcsp.discover import discover

        self.f = load_instance("weighted", ROOT / "tests/fixtures/vcsp/lift.wcnf")
        self.lib, self.info = discover(self.f, private=[1, 2], ports=[3], depth=2)
        self.rule = self.lib["entries"][0]["rule"]

    def test_derivation_and_reuse(self):
        from vcsp.library import apply_tree, compose
        from verifier.vcsp.dispatch import verify

        self.assertEqual(self.info["examples"][0]["after"], [1, 1, 3])
        self.assertEqual(verify(self.lib)["status"], "verified")
        path = self.lib["entries"][0]["derivation"]
        self.assertEqual(len(path), 2)
        other = convert(
            "weighted", [([-17, 9], 99), ([17, 21, 14, 15, 16], 13), ([-21, 44], 305), ([-44, 14], 2)]
        )
        doc, _ = compose(other, self.lib, {"m": 2}, depth=1, force=True)
        self.assertEqual(verify(doc)["price"], "1/4")
        self.assertEqual(apply_tree(doc, Formula.optimum)[0], other.optimum()[0])
        path[0]["emit"][0][2].pop()
        self.assertRaises(ValueError, verify, self.lib)

    def test_automatic_transport_and_negative_queries(self):
        from vcsp.transport import capacity, certificate
        from verifier.vcsp.dispatch import verify
        from verifier.vcsp.transport import packing

        parent = load_instance("weighted", ROOT / "tests/fixtures/vcsp/chain.wcnf")
        proof = certificate([self.rule], pair_limit=4, sample=parent)
        report = verify(proof)
        self.assertEqual(report["scope"], "implication")
        self.assertEqual(report["live_rate"], 1)
        self.assertEqual(report["full"], [0, 0, 0, 1, 1, 2, 4, 7])
        self.assertEqual(verify(certificate([self.rule], mode="literal"))["live_rate"], 2)
        for degree in range(1, 7):
            for limit in range(-1, 9):
                for e in range(8):
                    self.assertLessEqual(packing(e, degree, limit), capacity(e, degree, limit))
        for corrupt in (
            lambda d: d["parts"][0].update(rate=0),
            lambda d: d["full"].__setitem__(5, 1),
            lambda d: d.update(tail_rate=0),
            lambda d: d["sample"].update(positions=[]),
            lambda d: d["guards"][0].update(limit=5),
            lambda d: d["parts"][0]["groups"][0]["lost"].pop(),
        ):
            broken = deepcopy(proof)
            corrupt(broken)
            self.assertRaises(ValueError, verify, broken)

    def test_rejection_and_budget_diagnostics(self):
        from vcsp.discover import discover, extract
        from vcsp.guards import learn
        from vcsp.transport import certificate
        from verifier.vcsp.dispatch import verify

        open_case = certificate([learn()])
        self.assertEqual(verify(open_case)["status"], "incomplete")
        # A guard that reduces the number of literals with zero slot
        # drop is valid in its own right but cannot justify this segment.
        open_case["open"].clear()
        self.assertRaises(ValueError, verify, open_case)
        self.assertRaises(ValueError, extract, self.f, [1], [5])
        doc, info = discover(self.f, private=[1, 2], ports=[3], limit=1)
        self.assertTrue(info["truncated"])
        self.assertEqual(verify(doc)["status"], "incomplete")


if __name__ == "__main__":
    unittest.main()
