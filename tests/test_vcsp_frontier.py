"""Projection prices inferred from the output, including dropped links."""

import unittest
from copy import deepcopy
from itertools import combinations, product
from random import Random

from vcsp.core import Formula, convert
from vcsp.frontier import frontier
from vcsp.interfaces import match_projection
from vcsp.library import apply_tree, bundle, compose, projection
from vcsp.measure import delta
from vcsp.packing import WINDOWS
from vcsp.reduce import apply, lift
from vcsp.rewrite import rewrite
from vcsp.session import Session
from vcsp.weighted import clean, undo
from vcsp.windows import certificate, examples, parse_constraints, window
from verifier.vcsp.dispatch import verify
from verifier.vcsp.interfaces import conditions
from verifier.vcsp.steps import check_patch
from verifier.vcsp.windows import positions


class FamilyTests(unittest.TestCase):
    def test_repeated_search_on_all_profiles(self):
        examples = [
            ("weighted", [([1], 2), ([-1, 2], 8), ([-2], 1)], 0),
            ("signed", [([1], 2), ([1, -2], -8), ([-2], 1)], 2),
            ("minones", [(1,), (-1, 2), (-2, 3)], 1),
        ]
        for profile, rows, shift in examples:
            f = convert(profile, rows)
            s = Session()
            result = s.execute(f"project group {profile} 1 1 1 2 * *")
            self.assertEqual(result["scope"], "local-search")
            self.assertEqual(result["queries"], 1)
            doc, report = rewrite(f, {"m": 2}, library=bundle(s.entries), learn=False, depth=1)
            self.assertGreater(len(report["history"]), 1)
            self.assertEqual(doc["tree"]["match"]["constant"], shift)
            proof = verify(doc)
            self.assertEqual(proof["price"], "1/8")
            self.assertEqual(proof["projections"], len(report["history"]))
            value, ones = apply_tree(doc, Formula.optimum)
            self.assertEqual(f.optimum()[0], value)
            self.assertEqual(f.value(ones), value)
            self.assertEqual(doc["library"]["entries"][0], s.execute("select group"))
            bad = deepcopy(doc)
            bad["tree"]["match"]["constant"] = 17
            self.assertRaises(ValueError, verify, bad)
            bad = deepcopy(doc)
            bad["library"]["entries"][0]["window"].update(slots=[1, 1])
            self.assertRaises(ValueError, verify, bad)
            doc["tree"]["children"].append(doc["tree"]["children"][0])
            self.assertRaises(ValueError, verify, doc)

    def test_reuse_an_observation_without_reusing_its_conclusion(self):
        spec = window((1, 1), (2, 2))
        f = convert("minones", [[1], [-1, 2], [-2, 3]])
        absent = certificate(convert("minones", [[5]]), spec)
        self.assertFalse(verify(absent)["exists"])
        doc, _ = rewrite(f, {"m": 2}, library=absent, learn=False)
        self.assertEqual(verify(doc)["price"], "1/4")
        self.assertEqual(apply_tree(doc, Formula.optimum)[1], {1, 2, 3})
        # A match can exist while the chosen point makes all reductions
        # expensive. An unprofitable match isn't absent.
        open_case, _ = rewrite(f, {"m": "1/2"}, library=absent, learn=False)
        self.assertEqual(open_case["tree"]["absent"], [])
        open_case["tree"]["absent"].append("project-1")
        self.assertRaises(ValueError, verify, open_case)
        s = Session()
        s.execute("project group weighted 1 1 1 2 * *")
        s.execute("config experiments/vcsp/minority.json")
        s.execute("search")
        s.execute("unless group")
        s.execute("store split")
        s.execute("select split")
        self.assertEqual(s.tests[0], dict(window=window((1, 1), (1, 2)), exists=False))

    def test_mixed_branch_and_projection(self):
        from vcsp.library import entry
        from vcsp.pattern import RULE, action, template

        p = template("weighted", [["or", [1], None]], [])
        branch = entry("branch", dict(format=RULE, pattern=p, actions=[action(p, [1]), action(p, [-1])]))
        narrow = projection("short", "weighted", window((1, 1), (1, 1), ports=0))
        f = convert("weighted", [([1], 8), ([-1, 2], 6), ([-1, 3], 2)])
        doc, _ = compose(f, bundle([branch, narrow]), {"m": 2}, depth=3, force=True)
        self.assertEqual(doc["tree"]["use"], "branch")
        self.assertEqual(verify(doc)["projections"], 2)
        self.assertEqual(apply_tree(doc, Formula.optimum)[0], f.optimum()[0])

    def test_solve_after_checked_prefix_and_reject_unrelated_instance(self):
        from vcsp.facts import certificate as steps
        from vcsp.other import minones_policy, signed_policy
        from vcsp.runtime import Solver

        f = convert("minones", [[1], [-1, 2], [-2, 3]])
        s = Solver(minones_policy(), audit=True)
        original = bundle([projection("unit", "minones", window((1, 1), (1, 2)))])
        doc, _ = rewrite(f, {"m": 2}, library=original, learn=False, depth=1)
        for prefix in [doc, certificate(f, window((1, 1), (2, 2))), steps(f, probes=[])[0]]:
            self.assertEqual(s.solve(f, prefix=prefix), dict(true=[1, 2, 3], ones=3))
            self.assertEqual(s.stats["prefix-leaves"], 1)
            self.assertIsNone(s.solve(f, 2, prefix=prefix))
            self.assertEqual(s.solve(f, 4, prefix=prefix)["remaining"], 1)
            self.assertRaises(ValueError, s.solve, convert("minones", [[1]]), prefix=prefix)
        pinned, _ = steps(f, pins=[1], probes=[])
        self.assertRaises(ValueError, s.solve, f, prefix=pinned)
        f = convert("signed", [([1], 2), ([1, -2], -8), ([-2], 1)])
        signed = Solver(signed_policy(), audit=True)
        self.assertEqual(
            signed.solve(f, prefix=certificate(f, window((1, 1), (2, 2))))["penalty"], f.optimum()[0]
        )
        # A projected constant is a genuine k charge when a policy
        # compares this dynamic action with ordinary branches.
        joint = convert("minones", [[1, 2], [1, 3]])
        project_two = bundle([projection("joint", "minones", window((3, 3), (2, 2)))])
        s = Solver(minones_policy(), library=[project_two], audit=True)
        self.assertEqual(s.solve(joint, 1), dict(true=[1], remaining=0))
        self.assertEqual(s.stats["library-joint"], 1)
        self.assertIsNone(s.solve(joint, 0))

    def test_capacity_follows_the_losses(self):
        for roles, slots, rates in product((1, 4, 8), (3, 5, 6, 8), product((1, 2), repeat=2)):
            doc = frontier(roles, slots, rates)
            result = verify(doc)
            self.assertEqual(result["scope"], "projection-family")
            self.assertEqual(result["forms"], 16)
            self.assertEqual(result["rates"], list(rates))
        doc = frontier()
        self.assertEqual(verify(doc)["sizes"], 84)
        self.assertEqual(parse_constraints(doc["tests"]), WINDOWS)
        self.assertEqual(doc["bounds"][-1]["maximum"], [0, 0, 0, 4, 6, 8])
        self.assertEqual(frontier(rates=(1, 1))["bounds"][-1]["maximum"], [0, 0, 0, 3, 4, 5])
        self.assertRaises(ValueError, verify, doc, "weighted")

    def test_missing_mask_invalid_matching_and_unproved_price(self):
        good = frontier()
        for change in (
            lambda d: d["routes"].pop(),
            lambda d: d["routes"][0].update(active=[1]),
            lambda d: d["routes"][7].update(injection=[[1, 2], [2, 2]]),
            lambda d: d["routes"][7].update(injection=[[1, 0], [2, 1]]),
            lambda d: d["routes"][3].update(units=9),
            lambda d: d["routes"][2].update(omitted=0),
            lambda d: d["routes"][2].update(outputs=1),
            lambda d: d["bounds"][-1]["maximum"].__setitem__(3, 5),
            lambda d: d["tests"].pop(),
            lambda d: d["tests"][2]["window"].update(roles=[1, 5]),
            lambda d: d.update(rates=[1, 1]),
        ):
            bad = deepcopy(good)
            change(bad)
            self.assertRaises(ValueError, verify, bad)
        # Reject the too-large range in a global program too, even if the
        # certificate never mentions the independently learned frontier.
        bad = deepcopy(good["tests"])
        bad[2]["window"].update(roles=[1, 5])
        self.assertRaises(ValueError, conditions, dict(tests=bad, table=good["table"]))

    def test_propagation_is_exhaustive(self):
        # A match may need two disconnected components or a whole
        # shared tail at once. Compare every witness, not just the first.
        rng = Random(9442)
        for _ in range(120):
            n = rng.randint(2, 8)
            rows = [
                (rng.sample(range(1, n + 1), rng.randint(1, min(n, 5))), 3) for _ in range(rng.randint(1, 12))
            ]
            f = convert("weighted", rows)
            a, b = sorted(rng.choices(range(1, n + 1), k=2))
            lo, hi = sorted(rng.choices(range(1, len(rows) + 1), k=2))
            spec = window((a, b), (lo, hi), rng.choice((None, 0, 1, 3)), rng.choice((None, 0, 1, 2)))
            found = list(examples(f, spec))
            actual = {tuple(hit["private"]): hit["take"] for hit in found}
            expected = {
                roles: take
                for k in range(a, b + 1)
                for roles in combinations(sorted(f.variables), k)
                if (take := positions(f, roles, spec)) is not None
            }
            self.assertEqual(actual, expected)
            self.assertEqual(len(found), len(actual))

    def test_extreme_new_ranges_on_real_blocks(self):
        # Integral costs and a surrounding directed ring. All inputs are
        # already normalized with a parent matching. Most output circuits
        # have a zero coefficient, which tests the subcases of routing.
        rng = Random(762)
        doc = frontier()
        for count, size in [(4, 6), (6, 7), (8, 8)]:
            spec = window((count, count), (size, size), dirty=2)
            query = dict(window=spec, exists=False)
            conditions(dict(tests=[query], table=doc["table"]))
            trials = 0
            for _ in range(50):
                rows = [[] for _ in range(size)]
                for v in range(1, count + 1):
                    slots = rng.sample(range(size), rng.choice((3, 4)))
                    for i in slots:
                        rows[i].append(v if i != slots[0] else -v)
                if not all(rows):
                    continue
                rows[0] += [count + 1, count + 2]
                rows[1] += [count + 2, count + 3]
                rows.extend([-(count + i + 1), count + (i + d) % 4 + 1] for i in range(4) for d in (1, 2))
                f = convert("weighted", [(r, rng.randrange(1, 20)) for r in rows])
                if clean(f)[1]:
                    continue
                m = match_projection(f, doc["table"], spec)
                self.assertIsNotNone(m)
                self.assertEqual(m["private"], list(range(1, count + 1)))
                child = apply(f, m)
                self.assertEqual(check_patch(f, m, selectors=2), child)
                result, frames = clean(child, audit=True)
                observed = delta(f, result, ["m", "degree3", "degree4", "low_units"])
                drop = -observed["m"]
                self.assertGreaterEqual(drop, 1)
                self.assertGreaterEqual(observed["low_units"], -2 * drop)
                self.assertGreaterEqual(2 * observed["degree3"] + observed["degree4"], -4 * drop)
                value, ones = result.optimum()
                old = lift(f, m, undo(frames, ones))
                self.assertEqual(value, f.value(old))
                if trials == 0:
                    self.assertEqual(value, f.optimum()[0])
                trials += 1
                if trials >= 3:
                    break
            self.assertGreaterEqual(trials, 3)


if __name__ == "__main__":
    unittest.main()
