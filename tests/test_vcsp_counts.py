"""Count arbitrary left sides as guards and compositional price coordinates."""

import unittest
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random

from vcsp.core import convert, load_instance
from vcsp.counts import count, disjoint
from vcsp.library import apply_tree, bundle, compose, entry, projection
from vcsp.other import minones_policy
from vcsp.pattern import RULE, action, template
from vcsp.rewrite import rewrite
from vcsp.runtime import Solver
from vcsp.session import Session
from vcsp.windows import window
from verifier.vcsp.counts import left, maximum
from verifier.vcsp.counts import verify as check
from verifier.vcsp.dispatch import verify

ROOT = Path(__file__).resolve().parents[1]
F = ROOT / "tests/fixtures/vcsp/lift.wcnf"
POINT = {
    "m": "3/2",
    "copies": {"of": "opposite", "mode": "supports", "base": 2},
    "blocks": {"of": "opposite", "mode": "disjoint", "cap": 3, "base": "2/3"},
}


def opposite():
    s = Session()
    s.execute(f"extract weighted {F} 1")
    s.execute("observe opposite")
    return s


def chain():
    s = opposite()
    for name, args in [("many", "2 *"), ("last", "1 1")]:
        s.execute("select opposite")
        s.execute("simplify 1")
        s.execute(f"when-count opposite disjoint {args}")
        s.execute("store " + name)
    return bundle(s.entries)


class CountTests(unittest.TestCase):
    def test_pure_observation_and_aliases(self):
        s = opposite()
        self.assertEqual(verify(bundle(s.entries))["scope"], "observations")
        self.assertEqual(s.execute(f"count opposite {F}")["value"], 3)
        seen = s.execute(f"count opposite {F} disjoint 3")
        self.assertEqual(seen, dict(supports=[[0, 1], [0, 3], [1, 2]], used=[1, 2], value=2))
        f = convert("weighted", [([1, 2, 3], 1), ([-1, 4], 3), ([-2, 5], 4), ([-3, 6], 5)])
        item = left(s.entries[0])
        self.assertEqual(count(f, item, "disjoint", 3)["value"], 1)
        self.assertEqual(count(f, item, "supports")["value"], 3)
        # Both signed orientations have the same slots. So do x and y.
        g = convert("weighted", [([1, -2], 1), ([-1, 2], 5)])
        self.assertEqual(count(g, item, "supports")["value"], 1)
        self.assertEqual(count(g, item, "disjoint", 1)["used"], [0])
        doc, _ = compose(g, bundle(s.entries), POINT)
        self.assertEqual(verify(doc)["price"], "1")
        self.assertRaises(ValueError, compose, g, bundle(s.entries), POINT, force=True)
        s.execute("select opposite")
        s.execute("simplify 1")
        s.execute("when opposite 1:1")
        s.execute("store reuse")
        self.assertEqual(verify(compose(g, bundle(s.entries), POINT, depth=1, force=True)[0])["nodes"], 2)

    def test_complete_recount_after_every_move(self):
        f = load_instance("weighted", F)
        doc, report = rewrite(f, POINT, library=chain(), learn=False, depth=1)
        self.assertEqual([row["rules"] for row in report["history"]], [["many"], ["last"], ["last"]])
        result = verify(doc)
        self.assertEqual(result["counters"]["copies"], dict(initial=3, created=3, removed=6))
        self.assertEqual(result["counters"]["blocks"]["initial"], 2)
        self.assertEqual(result["price"], "1/12")
        self.assertEqual(apply_tree(doc, lambda g: g.optimum())[0], f.optimum()[0])
        simpler, _ = rewrite(f, {"m": "3/2"}, library=chain(), learn=False, depth=1)
        self.assertEqual(verify(simpler)["price"], "8/27")
        for update in (
            lambda d: d["tree"]["counts"]["copies"]["supports"].pop(),
            lambda d: d["tree"]["counts"]["blocks"].update(used=[0, 1]),
            lambda d: d["tree"]["counts"]["blocks"].update(used=[0], value=1),
            lambda d: d["tree"]["counts"]["blocks"].update(value=3),
            lambda d: d["tree"]["children"][0].update(use="many"),
            lambda d: d["tree"]["children"][0].pop("counts"),
            lambda d: d["tree"].update(use="opposite"),
            lambda d: d["point"]["blocks"].update(cap=None),
            lambda d: d["point"]["copies"].update(of="unknown"),
        ):
            damaged = deepcopy(doc)
            update(damaged)
            self.assertRaises(ValueError, verify, damaged)
        # A capped value of one is a complete existence check.
        altered = deepcopy(POINT)
        altered["copies"].update(cap=1)
        capped, _ = compose(f, chain(), altered, force=True, depth=1)
        self.assertEqual(verify(capped)["price"], "1")

    def test_query_prices_drive_branch_choice(self):
        f = convert("minones", [[1, 2, 3], [-1, 2, 3], [2, 4]])
        # Each pin is an exhaustive split. Different assignment signs
        # can expose new positive units in a later state.
        pin = template("minones", [["or", [1], "x"]], [], widths={"x": [0, 2]})
        rule = dict(format=RULE, pattern=pin, actions=[action(pin, [v]) for v in (1, -1)])
        unit = template("minones", [["or", [1], None]], [])
        doc = bundle([entry("split", rule), dict(id="unit-p", pattern=unit, outside=[], origin="manual")])
        zero, raw = compose(f, doc, {"m": 2}, depth=1, force=True)
        counted, stats = compose(
            f,
            doc,
            {"m": 2, "earned": {"base": "1/4", "of": "unit-p", "mode": "supports"}},
            depth=1,
            force=True,
        )
        self.assertNotEqual(zero["tree"]["match"]["roles"], counted["tree"]["match"]["roles"])
        self.assertLess(Fraction(stats["price"]), Fraction(raw["price"]))
        self.assertGreater(verify(counted)["counters"]["earned"]["created"], 0)
        self.assertEqual(Solver(minones_policy(single=True)).solve(f, prefix=counted)["ones"], f.optimum()[0])

    def test_projection_as_counter(self):
        for profile in ("weighted", "signed", "minones"):
            raw = [[1], [-1, 2], [-2, 3]]
            f = convert(profile, raw if profile == "minones" else [(c, 1) for c in raw])
            w = projection("shape", profile, window((1, 2), (1, 3)))
            point = {"m": 2, "count": {"of": "shape", "mode": "disjoint", "cap": 2, "base": "3/2"}}
            doc, _ = rewrite(f, point, library=bundle([w]), learn=False, depth=1)
            self.assertEqual(verify(doc)["counters"]["count"]["initial"], 2)
            self.assertEqual(apply_tree(doc, lambda g: g.optimum())[0], f.optimum()[0])

    def test_packing_and_occurrence_enumerations(self):
        rng = Random(43)
        for _ in range(120):
            family = sorted({tuple(sorted(rng.sample(range(7), rng.randint(1, 4)))) for j in range(10)})
            cap = rng.randint(1, 4)
            expected = max(
                k
                for k in range(cap + 1)
                if any(
                    len(set().union(*subset)) == sum(map(len, subset)) for subset in combinations(family, k)
                )
            )
            self.assertEqual(len(disjoint(family, cap)), expected)
            self.assertEqual(maximum(family, cap), expected)
            rows = [rng.choices([-1, 1, -2, 2, 3, -4], k=rng.randint(1, 3)) for j in range(5)]
            for profile in ("weighted", "signed", "minones"):
                p = template(
                    profile, [["or", [1], "a"], ["or", [-1, 2], "b"]], [], widths={"a": [0, 2], "b": [0, 1]}
                )
                f = convert(profile, rows if profile == "minones" else [(c, 1) for c in rows])
                target = dict(pattern=p, outside=[])
                spec = (target, "disjoint", cap)
                evidence = count(f, *spec)
                self.assertEqual(check(f, {"name": spec}, {"name": evidence})["name"], evidence["value"])

    def test_bad_counter_scope(self):
        s = opposite()
        for cmd in (
            "when-count opposite disjoint 33 *",
            "when-count opposite bad 0 *",
            "when-count opposite supports 4 2",
            "when-count missing supports 0 1",
        ):
            self.assertRaises(ValueError, s.execute, cmd)
        item = left(s.entries[0])
        self.assertRaises(ValueError, count, convert("signed", []), item, "supports")
        self.assertRaises(ValueError, count, convert("weighted", []), item, "disjoint")
        self.assertRaises(ValueError, compose, convert("weighted", []), chain(), {"m": POINT["blocks"]})


if __name__ == "__main__":
    unittest.main()
