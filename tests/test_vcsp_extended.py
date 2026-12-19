"""Guards with shared names, iterative learning and four-dimensional replay."""

import unittest
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from random import Random

from tests.vcsp_directed import graph_instance, regular
from vcsp.attain import certificate as attainment
from vcsp.core import Formula, convert, load_instance, rational, read
from vcsp.discover import discover
from vcsp.embedding import inspect, matches
from vcsp.guards import neighbourhood
from vcsp.library import apply_tree, bundle, compose, entry
from vcsp.optimize import lower
from vcsp.pattern import RULE, action, template
from vcsp.policy import fixed_rows, weighted
from vcsp.rewrite import rewrite
from vcsp.runtime import Solver
from vcsp.session import Session
from verifier.vcsp.attain import check_sample
from verifier.vcsp.bounds import classes, possibilities
from verifier.vcsp.dispatch import verify
from verifier.vcsp.predicates import occurrence

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/fixtures/vcsp"
POINT = ["1.297386698494", "0.932507026119", "0.947723197450", "0.978813415111"]


class OnlineTests(unittest.TestCase):
    def test_relearn_when_a_later_step_exposes_a_new_shape(self):
        f = load_instance("weighted", FIX / "lift.wcnf")
        doc, report = rewrite(f, {"m": "3/2"}, slots=2, limit=2000)
        self.assertGreater(report["searches"], 1)
        self.assertGreater(len(report["history"]), 1)
        self.assertEqual(verify(doc)["price"], "32/243")
        self.assertFalse(report["truncated"])
        value, ones = apply_tree(doc, Formula.optimum)
        self.assertEqual(f.optimum()[0], value)
        self.assertEqual(f.value(ones), value)
        self.assertEqual(verify(doc)["absences"], len(doc["library"]["entries"]))
        second, info = rewrite(f, {"m": 2}, library=doc["library"], learn=False)
        self.assertEqual(verify(second)["price"], "1/32")
        self.assertNotIn("searches", info)
        leaf = doc["tree"]
        while "use" in leaf:
            (leaf,) = leaf["children"]
        leaf["residual"]["offset"] = 1234567
        self.assertRaises(ValueError, verify, doc)

    def test_absence_requires_exhaustion_even_on_unvisited_branches(self):
        f = load_instance("weighted", FIX / "lift.wcnf")
        learned, _ = discover(f, private=[1, 2], ports=[3])
        # A match exists, yet this choice of point prefers doing nothing.
        doc, stats = rewrite(f, {"m": "1/2"}, library=learned, learn=False)
        self.assertFalse(verify(doc)["improves"])
        self.assertEqual(stats["absent"], [])
        doc["tree"]["absent"] = ["auto-1"]
        self.assertRaises(ValueError, verify, doc)
        failure, _ = rewrite(f, {"m": 2}, slots=1)
        self.assertEqual(verify(failure)["status"], "incomplete")

    def test_sign_sensitive_guard_binds_a_particular_port(self):
        p = neighbourhood(1, 1, (0,))
        rule = dict(format=RULE, pattern=p, actions=[action(p, keep=[], emit=[["or", [2], [0, 1]]])])
        # Use the join only if there is a separate negative unit on
        # its explicit port. The other polarity does not qualify.
        unit = template("weighted", [["or", [-1], None]], [])
        query = dict(pattern=unit, outside=[], bind=[[1, 2]], exists=True)
        data = bundle([entry("join", rule, tests=[query])])
        f = convert("weighted", [([1, 2], 3), ([-1, 3], 2), ([-2], 5), ([3], 7)])
        doc, _ = compose(f, data, {"m": 2}, force=True, depth=1)
        self.assertTrue(verify(doc)["improves"])
        self.assertEqual(doc["tree"]["match"]["roles"][1], 2)
        self.assertEqual(apply_tree(doc, Formula.optimum)[0], f.optimum()[0])
        query["bind"] = [[1, -2]]
        self.assertRaises(ValueError, verify, doc)
        query["exists"] = False
        self.assertEqual(verify(doc)["price"], "1/2")
        query["bind"][0][1] = 3
        self.assertRaises(ValueError, verify, data)

    def test_interactive_when_uses_a_snapshot(self):
        s = Session()
        s.execute(f"extract weighted {FIX / 'lift.wcnf'} 1 | 3")
        s.execute("simplify 1")
        s.execute("store first")
        s.execute(f"extract weighted {FIX / 'lift.wcnf'} 1 2 | 3")
        s.execute("simplify 2")
        s.execute("when first 1:1 2:3")
        self.assertEqual(s.execute("store next")["status"], "verified")
        self.assertEqual(s.entries[1]["tests"][0]["bind"], [[1, 1], [2, 3]])
        self.assertRaises(ValueError, s.execute, "unless first 1:99")
        self.assertRaises(ValueError, s.execute, "when missing")

    def test_independent_pattern_existence(self):
        rng = Random(87)
        for profile in ("weighted", "minones", "signed"):
            weights = "hard" if profile == "minones" else "*"
            p = template(
                profile,
                [["or", [1, 2], "a"], ["or", [-1], "b"]],
                [1],
                widths={"a": [0, 1], "b": [0, 2]},
                weights=weights,
            )
            for _ in range(60):
                rows = [
                    [rng.choice([-1, 1]) * rng.randint(1, 4) for _ in range(rng.randint(1, 3))]
                    for _ in range(rng.randint(2, 6))
                ]
                f = convert(profile, rows if profile == "minones" else [(r, 1) for r in rows])
                match = occurrence(f, p)
                self.assertEqual(match is not None, next(matches(f, p), None) is not None)
                if match is not None:
                    inspect(f, p, match)
        f = convert("minones", [[4, 4]])
        aliased = template("minones", [["or", [1, 2], None]], [])
        self.assertIsNotNone(occurrence(f, aliased))
        self.assertIsNotNone(next(matches(f, aliased), None))


class ExtendedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = weighted(point=POINT)

    def test_refit_subset_of_extended_prices(self):
        fixed = self.policy
        cheaper = weighted(features=2, tree=fixed["tree"], pairs=fixed["pairs"])
        self.assertEqual(cheaper["point"]["low_units"], "1")
        self.assertEqual(cheaper["point"]["degree4"], "1")
        self.assertEqual(verify(cheaper)["status"], "verified")

    def test_selector_charges_for_the_full_family(self):
        from vcsp.pattern import grouped, head_template
        from vcsp.transport import certificate

        rules = []
        for key in self.policy["tree"]["routes"]:
            p = head_template("weighted", key.split(), dirty=False)
            a = grouped(p, self.policy["pairs"]["rules"][key])
            rules.append(dict(format=RULE, pattern=p, actions=[a]))
        result = verify(certificate(rules, pair_limit=4))
        self.assertEqual(result["steps"], 99)
        self.assertEqual(result["step_rate"], 2)
        # If the same name is dropped in several outputs, it is
        # sufficient to pay for it once, but the loss cannot be omitted.
        index = next(i for i, r in enumerate(certificate(rules)["parts"]) if r["paid"])
        doc = certificate([rules[index]])
        self.assertEqual(verify(doc)["status"], "verified")
        doc["step_rate"] = 0
        self.assertRaises(ValueError, verify, doc)

    def test_rebuild_every_side_before_pruning(self):
        p = self.policy
        checked = verify(p, "weighted")
        self.assertEqual(checked["classes"], 342)
        self.assertEqual(checked["enabled_pairs"], 99)
        self.assertGreater(checked["neighbours"], 0)
        self.assertGreater(checked["probes"], 0)
        self.assertEqual(checked["assumptions"], [])
        domain = classes(8)
        generated = dict((id(record), terms) for record, terms in fixed_rows(p["tree"], "low_units", True))
        from verifier.vcsp.bounds import bindings
        from verifier.vcsp.interfaces import conditions

        windows = conditions(p["tree"]["interfaces"])
        for phase in p["tree"]["phases"]:
            cap, every, marked = phase["cap"], phase["units"], phase["marked"]
            for node in phase["tests"]:
                key = tuple(node["star"])
                for pivot, pins, contact, worst in bindings(
                    node, key, domain, True, cap, every, marked, phase["covered"]
                ):
                    (row,) = [c for c in node.get("alternatives", [node]) if c["worst"] is worst]
                    for i, side in enumerate(generated[id(row)]):
                        raw = possibilities(
                            pivot,
                            domain[pivot],
                            i == 0,
                            len(pins[i]) > 1,
                            cap,
                            every,
                            phase["covered"],
                            "low_units",
                            True,
                            None,
                            True,
                            contact,
                            marked,
                            phase["unpriced"],
                            windows,
                        )
                        self.assertTrue(set(side) <= raw, (key, pivot, i))
                        self.assertTrue(
                            all(
                                any(x[0] <= y[0] and all(a >= b for a, b in zip(x[1:], y[1:])) for y in side)
                                for x in raw
                            )
                        )

    def test_tangents_for_a_fixed_tree(self):
        doc = lower(self.policy)
        result = verify(doc)
        self.assertEqual(result["scope"], "fixed-effect-system")
        self.assertLessEqual(result["gap_units"], 10)
        self.assertTrue(1 < rational(doc["lower"]) <= rational(POINT[0]))
        for mutate in (
            lambda d: d["cuts"].pop(),
            lambda d: d["cuts"][0].update(multiplier="-1"),
            lambda d: d.update(lower=str(rational(doc["lower"]) + Fraction(1, 10**18))),
        ):
            bad = deepcopy(doc)
            mutate(bad)
            self.assertRaises(ValueError, verify, bad)

    def test_examples_reach_both_arms_of_all_three_tangents(self):
        prices = read(ROOT / "experiments/vcsp/prices.json")
        self.assertEqual({k: str(rational(v)) for k, v in prices.items()}, self.policy["point"])
        cases = [load_instance("weighted", FIX / f"attain-{i}.wcnf") for i in (3, 4, 5)]
        proof = lower(self.policy)
        history = {}
        weighted_case = convert(
            "weighted", [(row.args, 7 if i == 0 else 1) for i, row in enumerate(cases[0].factors)]
        )
        doc = attainment(proof, [weighted_case, *cases[1:]], minimize=True, report=history)
        self.assertEqual(sum(r["accepted"] for r in history["minimization"]), 1)
        for r in history["minimization"]:
            self.assertEqual(r["last_pass"], r["slots"] + r["literals"])
        answer = verify(doc)
        self.assertEqual(answer["scope"], "realized-root-effects")
        self.assertEqual(answer["gap_units"], 1)
        self.assertEqual(answer["lower"], "1297386698493/1000000000000")
        self.assertEqual(sorted(r["slots"] for r in answer["samples"]), [12, 15, 28])
        solver = Solver(self.policy, audit=True)
        for f in cases:
            self.assertEqual(solver.solve(f)["penalty"], f.optimum()[0])
        self.assertRaises(ValueError, attainment, proof, cases[1:])
        i = next(i for i, s in enumerate(doc["samples"]) if s["result"] == "free")
        sample, cut = doc["samples"][i], proof["cuts"][i]
        for damage in (
            lambda s: s.update(pivot=-s["pivot"]),
            lambda s: s.update(result="unit"),
            lambda s: s["arms"].pop(),
            lambda s: s["effects"][0].__setitem__(1, -12),
            lambda s: s["arms"][0]["steps"].pop(),
            lambda s: s["arms"][1]["steps"].reverse(),
            lambda s: s["arms"][0]["injection"].pop(),
            lambda s: s["input"]["factors"].append(s["input"]["factors"][0]),
            lambda s: s["input"].update(ceiling=999),
            lambda s: s["injection"].__setitem__(0, s["injection"][1]),
        ):
            bad = deepcopy(sample)
            damage(bad)
            self.assertRaises(ValueError, check_sample, bad, self.policy, cut)
        self.assertRaises(ValueError, check_sample, sample, self.policy, proof["cuts"][(i + 1) % 3])

    def test_shortening_on_a_paid_port_loses_a_distinct_cubic_name(self):
        from verifier.vcsp.interfaces import conditions

        key = (2, 1, 0, 0, 1)
        windows = conditions(self.policy["tree"]["interfaces"])

        def cases(paid):
            return possibilities(
                key,
                classes(8)[key],
                True,
                False,
                3,
                False,
                True,
                "low_units",
                True,
                extended=True,
                contact=(-1, 1, paid, False),
                windows=windows,
            )

        self.assertIn((-7, -5, -4, 0), cases(False))
        self.assertNotIn((-7, -5, -4, 0), cases(True))
        self.assertIn((-7, -6, -1, 0), cases(True))

    def test_bad_neighbour_schedule_or_projection(self):
        def first(p, tag):
            return next(c for s in p["tree"]["phases"] for c in s["tests"] if tag in c)

        for change in (
            lambda p: first(p, "inspect")["alternatives"].pop(),
            lambda p: first(p, "inspect")["alternatives"][0].update(focus=2),
            lambda p: first(p, "inspect")["alternatives"][0].update(marked=[True, 0]),
            lambda p: first(p, "probe")["alternatives"].pop(),
            lambda p: first(p, "probe")["alternatives"][0].update(result="other"),
            lambda p: p["tree"]["phases"][0].update(marked=True),
            lambda p: p["tree"]["phases"][0].update(unpriced=True),
            lambda p: p["tree"]["interfaces"]["tests"][0]["window"].update(ports=2),
            lambda p: p["tree"]["interfaces"]["tests"].clear(),
            lambda p: p["tree"]["interfaces"]["table"]["regions"].pop(),
            lambda p: p["tree"]["layer"]["pattern"].update(weights=[1, 1]),
            lambda p: p["tree"]["layer"]["pattern"]["tails"].update(shared=[2, None]),
            lambda p: p["projection"].pop(),
            lambda p: p["tree"]["routes"].popitem(),
            lambda p: next(r for r in p["tree"]["routes"].values() if r["paid"])["paid"].pop(),
            lambda p: p["tree"]["pairs"].update(edge="1.001"),
            lambda p: p["tree"]["pairs"].update(vertices=[1, -1, -1]),
            lambda p: p["tree"]["pairs"]["regions"][1][3].__setitem__(0, 0),
            lambda p: p["tree"].update(horizon=11),
            lambda p: p["point"].update(degree4="0.8"),
            lambda p: p["accounting"]["parts"][0].update(rate=0),
        ):
            bad = deepcopy(self.policy)
            change(bad)
            self.assertRaises((ValueError, KeyError), verify, bad)

    def test_graph_terminal_and_recentring(self):
        rng = Random(123)
        solver = Solver(self.policy, audit=True)
        stats = Counter()
        for _ in range(100):
            f = regular(6, rng.choice((3, 4, 5)), rng)
            self.assertEqual(solver.solve(f)["penalty"], f.optimum()[0])
            stats.update(solver.stats)
        wide = load_instance("weighted", FIX / "port4.wcnf")
        self.assertEqual(solver.solve(wide)["penalty"], wide.optimum()[0])
        self.assertGreater(solver.stats["probe-port4"], 0)
        stats.update(solver.stats)
        # A cubic neighbourhood in which the other end of the edge
        # is selected. With six names a window often closes it earlier.
        recentered = convert(
            "weighted",
            [
                ((1, 2), 16),
                ((2, -3), 33),
                ((3, -4), 15),
                ((4, -5), 51),
                ((5, -6), 100),
                ((6, -7), 73),
                ((7, -8), 81),
                ((8, -1), 6),
                ((3, -7, -5), 65),
                ((6, -8), 78),
                ((1, -4, -2), 25),
            ],
        )
        self.assertEqual(solver.solve(recentered)["penalty"], recentered.optimum()[0])
        self.assertGreater(solver.stats["recentered"], 0)
        for kind in ("port", "layer", "tails"):
            self.assertGreater(stats[kind], 0, stats)
        groups = [k.removeprefix("probe-") for k in stats if k.startswith("probe-")]
        self.assertTrue(any("/" in s for s in groups))
        observed = {label for s in groups for label in s.split("/")}
        self.assertTrue(
            {"unit", "free", "triple", "triple_unit", "rare", "mixed", "port4"} <= observed, observed
        )
        for _ in range(4):
            f = graph_instance(4, rng)
            self.assertEqual(solver.solve(f)["penalty"], f.optimum()[0])
            self.assertEqual(solver.stats["terminal"], 1)
            self.assertGreater(solver.stats["pair-visits"], 0)


if __name__ == "__main__":
    unittest.main()
