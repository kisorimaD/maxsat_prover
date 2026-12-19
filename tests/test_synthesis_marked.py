"""Small independent checks for the marked degree-five refinement."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import unittest

from priority.solve import BASES, Solver, mass, measure_features, read_wcnf
from search.synthesis import marked
from search.synthesis.short import polish_free
from synthesis.language import digest, language, normalize
from synthesis.priority import alternatives, scenario
from verifier.v3 import marked as replay
from verifier.v3.attainment import fallback, ordered_cleanup
from verifier.v3.priority import features
from marked_examples import collision, directed, five_slots, packings
from test_synthesis import config, oracle


class Marks(unittest.TestCase):
    def setUp(self):
        self.bases = (*BASES, F(999, 1000), F(199, 200))
        self.order = marked.selection()["order"]

    def test_feature_contract(self):
        data = config("priority-marked")
        desc = language(normalize(data))
        self.assertEqual(desc["version"], "3.5")
        self.assertNotEqual(digest(desc), digest(language(normalize(config("priority-incidence")))))
        for invalid in [dict(marked=1, incidence=True), dict(marked=True), dict(marked=False, incidence=True)]:
            data["domain"] = dict(kind="priority", policy="free", **invalid)
            with self.assertRaises(ValueError):
                normalize(data)
        for k in range(4):
            rows = five_slots([2]*5, k)
            actual = measure_features(rows, self.bases)
            self.assertEqual(list(actual), features(rows, 8))
            self.assertEqual(actual[-1], min(k, 2))
            self.assertEqual(mass(rows, self.bases), mass(rows, self.bases[:7])*self.bases[-1]**min(k, 2))
        high = rows+(((1, 2, 3), 9),)
        self.assertEqual(features(high, 8)[7], 0)
        self.assertEqual(measure_features(high, self.bases)[7], 0)
        with self.assertRaises(ValueError):
            Solver(bases=self.bases, five_order=["unit"]*3)

    def test_dominating_order(self):
        proof = marked.selection()
        replay.selection(proof)
        self.assertEqual(len(proof["trials"]), 6)
        self.assertEqual(proof["coordinates"], 122)
        self.assertEqual(sorted(t["improved"] for t in proof["trials"]), [0, 1, 10, 122, 122, 122])
        for rival in proof["trials"]:
            if rival["improved"]:
                with self.assertRaises(ValueError):
                    replay.selection(dict(proof, order=rival["order"]))
        bad = deepcopy(proof)
        bad["trials"][1]["improved"] = 0
        with self.assertRaises(ValueError):
            replay.selection(bad)

    def test_rounding_does_not_move_tangent(self):
        # The row q U <= 1 overshoots by < 10^-12. Only U can move.
        point = [F(5, 4), F(7, 8), F(4, 5)+F(1, 10**13)]
        cuts = [((1, 0, 1),), ((-1, 0, 0),)]
        adjusted = polish_free(point, [0, 1], cuts)
        self.assertEqual(adjusted[:2], point[:2])
        self.assertGreater(point[0]*point[2], 1)
        self.assertLess(adjusted[0]*adjusted[2], 1-F(1, 10**10))
        self.assertEqual(polish_free(point, [0, 1, 2], cuts), point)
        self.assertEqual(polish_free(adjusted, [0, 1], cuts), adjusted)

    def test_executable_tie_breaks(self):
        with Solver(bases=self.bases, five_order=self.order) as chosen, Solver() as legacy:
            for unit, centre in ((False, -2), (True, 6)):
                raw = collision(unit)
                _, parent = chosen.clean(raw)
                self.assertEqual(len(parent), len(raw))
                decisions = []
                for solver in (legacy, chosen):
                    info = {}
                    rule, _ = solver.step(parent, observation=info)
                    self.assertEqual(rule, "five-32")
                    decisions.append(info["assignments"][0][0])
                self.assertEqual(decisions, [1, centre])
                self.assertEqual(chosen.optimum(raw), sum(w for _, w in raw)-oracle(raw))

    def test_support_cleanup_preserves_order(self):
        rows = read_wcnf(Path(__file__).parent/"fixtures/priority/attain-cubic.wcnf")
        with Solver() as solver:
            paid, parent = solver.clean(rows)
            self.assertEqual(ordered_cleanup(rows, solver.last), (paid, parent))
            altered = deepcopy(solver.last)
            altered["formula"]["clauses"].reverse()
            with self.assertRaisesRegex(ValueError, "ordered"):
                ordered_cleanup(rows, altered)

            first = dict(op="assign-both", by="first", index=1)
            second = dict(first, index=0)
            rule = dict(kind="try", program=dict(first, then=second))
            _, raw = alternatives(parent, first)[0]
            self.assertEqual(solver.clean(raw)[1], ())
            self.assertEqual(fallback(parent, dict(extension=rule), solver.last),
                             "empty residual before second step")
            with self.assertRaises(ValueError):
                fallback(parent, dict(extension=rule), None)
            with self.assertRaises(ValueError):
                fallback(parent, dict(extension=dict(rule, program=first)), solver.last)

    def test_directed_recovery(self):
        with Solver(bases=self.bases, five_order=self.order) as solver:
            for name, rows in directed():
                with self.subTest(case=name):
                    _, parent = solver.clean(rows)
                    self.assertEqual(len(parent), len(rows))
                    rule, children = solver.step(parent)
                    changes = scenario(parent, children, self.bases)
                    if name == "guard":
                        self.assertEqual((rule, changes[0][0], changes[0][-1]), ("guard", 0, -1))
                    else:
                        self.assertEqual([-e[0] for e in changes], list(map(int, name.split("/")[1:3])))
                    if name == "five-32/4/2":
                        self.assertEqual(changes[0][-1], -2)
                    if name == "singleton-branch/8/1/wide/lost=7,0":
                        self.assertEqual(changes, ((-8, -7, -1, -1, 0, 0, -1, 0),
                                                   (-1, 0, -1, 0, 0, 0, -1, 0)))
                    self.assertEqual(solver.assignment(rows)[0], sum(w for _, w in rows)-oracle(rows))

    def test_saturated_mixed_packing(self):
        from collections import Counter

        counts = Counter()
        for n, rows in packings():
            counts[n] += 1
            sizes = sorted(len(set(c)-{1}) for c in rows[1:])
            self.assertEqual(sizes, [3]*7 if n == 7 else [2]*3+[3]*4)
        self.assertEqual(counts, {6: 174, 7: 24})

    def test_joint_widths(self):
        row = dict(family="five-32", drops=[3, 2])
        catalog = {}
        for variant in marked.exact_five(self.order):
            powers = [list(marked.expand(row, [-d, 0, d, 0, 0, 0], i, variant))
                      for i, d in enumerate((3, 2))]
            catalog[variant["part"]] = variant["long_removed"], powers
        self.assertEqual(len(catalog), 60)
        self.assertEqual(catalog, {tag: (lost, powers) for tag, lost, powers in replay.width_five()})
        visited = set()
        # A concrete normalized example for every ordered width tuple.
        # The last example also exceeds the width cap on both sides.
        with Solver(bases=self.bases, five_order=self.order) as solver:
            for widths in [*product((2, 3, 4), repeat=5), (11, 3, 2, 2, 33)]:
                raw = five_slots(widths)
                _, parent = solver.clean(raw)
                self.assertEqual(len(parent), len(raw))
                observation = {}
                rule, children = solver.step(parent, observation=observation)
                self.assertEqual((rule, observation["assignments"]), ("five-32", [[1], [-1]]))
                key = "widths="+",".join("".join(str(min(w, 4)) for w in sorted(side))
                                          for side in (widths[:3], widths[3:]))
                visited.add(key)
                changes = scenario(parent, children, self.bases)
                self.assertEqual([p[0] for p in changes], [-3, -2])
                for actual, expected in zip(changes, catalog[key][1]):
                    self.assertTrue(all(x >= y for x, y in zip(actual, expected)), (widths, actual, expected))
        self.assertEqual(visited, catalog.keys())


if __name__ == "__main__":
    unittest.main()
