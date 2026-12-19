"""Executable checks for shared costs, generic windows and their negative information."""

import unittest
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random

from tests.vcsp_directed import regular
from vcsp.core import assignments, convert, load_instance, read
from vcsp.discover import adjacent_layers, discover, layer_pattern, simplify
from vcsp.edge import maximum, terminal
from vcsp.embedding import instantiate, matches
from vcsp.interfaces import (
    emit,
    match_projection,
    synthesize,
    tail_projection,
    tail_table,
    triples,
)
from vcsp.library import bundle, entry
from vcsp.packing import WINDOWS, external_count, external_uses, inventory
from vcsp.reduce import apply, lift
from vcsp.session import Session
from vcsp.transport import certificate as transport
from vcsp.weighted import clean
from vcsp.windows import certificate, examples, parse_constraints, tests_for, window
from verifier.vcsp.dispatch import verify
from verifier.vcsp.interfaces import conditions
from verifier.vcsp.packing import allocations, crossings, external_incidences
from verifier.vcsp.predicates import applicable
from verifier.vcsp.steps import check_patch
from verifier.vcsp.windows import occurrence

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/fixtures/vcsp"


class Layers(unittest.TestCase):
    def test_equal_slice_on_arbitrary_weights(self):
        for profile in ("weighted", "signed"):
            p = layer_pattern(profile)
            found = simplify(p, depth=1)
            rule = found["rule"]
            self.assertEqual(verify(rule)["weights"], "common-layer")
            (a,) = rule["actions"]
            self.assertEqual(a["emit"], [["or", [], [0, 1]]])
            self.assertEqual(verify(transport([rule]))["status"], "incomplete")
            self.assertEqual(verify(bundle([entry("layer", rule)]))["status"], "verified")
            for tail, w, v in product(((), (2,), (-2, 3, 4)), (1, 8, 2**80), (2, 8, 2**80 + 1)):
                f = convert(profile, [((1, *tail), w), ((-1, *reversed(tail)), v), ((1, -3), 9)])
                _, m = next(adjacent_layers(f))
                self.assertIn(m, list(matches(f, p)))
                g = instantiate(f, p, a, m)
                self.assertLessEqual(len(g.factors), len(f.factors))
                for ones in assignments(f.variables):
                    self.assertEqual(f.value(ones), g.value(ones))
            p["private"] = [1]
            self.assertRaises(ValueError, verify, rule)

    def test_sharing_must_be_observed(self):
        p = layer_pattern("weighted")
        rule = simplify(p)["rule"]
        f = convert("weighted", [((1, 2), 1), ((-1, 3), 1)])
        self.assertFalse(list(adjacent_layers(f)))
        self.assertFalse(list(matches(f, p)))
        p["tails"]["other"] = [0, None]
        p["rows"][1][2] = "other"
        self.assertRaises(ValueError, verify, rule)
        example = convert("weighted", [((1, 2), 7), ((-1, 2), 8), ((1, -3), 1)])
        doc, _ = discover(example, slots=2)
        self.assertEqual(doc["entries"][0]["rule"]["pattern"]["weights"], "layer")
        self.assertEqual(verify(doc)["status"], "verified")


class Monotone(unittest.TestCase):
    def test_all_integer_points_and_scalings(self):
        circuits = synthesize()
        self.assertEqual(verify(circuits)["slots"], [5, 3])
        for a in range(10):
            for b, c in product(range(a + 1), repeat=2):
                k = Fraction(101, 13)
                table = [3 + x * k for x in (a, b, c, 0)]
                offset, out = emit(circuits, table, [(4,), (-5,)], 7)
                for bits in range(4):
                    external = {x for x, t in ((4, bits & 1), (5, not (bits & 2))) if t}
                    price = min(offset + sum(g.at(external | s) for g in out) for s in assignments((7, 8)))
                    self.assertEqual(price, table[bits])
        self.assertRaises(ValueError, emit, circuits, [1, 2, 0, 0], [(3,), (4,)], 5)

    def test_corrupt_circuit(self):
        for change in (
            lambda d: d["regions"].pop(),
            lambda d: d["regions"].reverse(),
            lambda d: d["regions"][0][1].__setitem__(0, 0),
            lambda d: d["regions"][1][2][2].__setitem__(0, 0),
            lambda d: d["regions"][0][0][1].append(2),
            lambda d: d["regions"][0][0][2].__setitem__(1, False),
        ):
            doc = synthesize()
            change(doc)
            self.assertRaises(ValueError, verify, doc)

    def test_window_on_intersecting_tails(self):
        f = load_instance("weighted", FIX / "tails.wcnf")
        table, tails = tail_table(f, list(range(6)), [1, 2, 3])
        self.assertEqual(table, [9, 3, 2, 0])
        self.assertEqual(tails, [(4, 5), (5, 6)])
        spec = window((3, 3), (6, 8), dirty=2)
        result = certificate(f, spec)
        self.assertEqual(verify(result)["price"], "1/2")
        step = result["patch"]
        self.assertEqual(len(step["put"]), 5)
        g = apply(f, step)
        for ones in assignments((4, 5, 6)):
            sol = min((ones | x for x in assignments((7, 8))), key=g.value)
            answer = lift(f, step, sol)
            self.assertTrue(answer <= f.variables)
            self.assertEqual(g.value(sol), f.value(answer))
        for mutate in (
            lambda d: d["witness"]["take"].pop(),
            lambda d: d.update(witness=None),
            lambda d: d["query"]["window"].update(ports=1),
            lambda d: d["patch"]["put"][2][1].__setitem__(0, 1),
            lambda d: d["patch"]["put"][2].__setitem__(2, 4),
            lambda d: d.update(price="1/3"),
        ):
            bad = deepcopy(result)
            mutate(bad)
            self.assertRaises(ValueError, verify, bad)
        self.assertRaises(ValueError, check_patch, f, step)
        self.assertEqual(check_patch(f, step, selectors=2), g)

    def test_equal_and_opposite_tail_bits(self):
        for a, b in [((4, 5), (4, 5)), ((4,), (-4,)), ((4, 5), (-5, 6)), (tuple(range(4, 150)), (4, 5))]:
            f = convert(
                "weighted",
                [((-1,), 4), ((-2,), 2), ((-3,), 3), ((1, -2, -3), 4), ((1, 2, *a), 13), ((1, 3, *b), 12)],
            )
            doc = certificate(f, window((3, 3), (6, 6), dirty=2))
            self.assertTrue(verify(doc)["projected"])
            # The independent flag table is valid on every reachable
            # assignment even when the two tails are correlated.
            step = tail_projection(f, synthesize(), (1, 2, 3), range(6))
            self.assertEqual(len(step["put"]), 3)
            self.assertEqual(check_patch(f, step, selectors=2), apply(f, step))
            self.assertLessEqual(len(doc["patch"]["put"]), 3)
            if a == b:
                self.assertEqual(len(doc["patch"]["put"]), 1)


class Windows(unittest.TestCase):
    def test_full_presence_and_absence(self):
        rng = Random(81)
        for profile in ("weighted", "minones", "signed"):
            for _ in range(24):
                clauses = [rng.sample(range(1, 8), rng.randrange(1, 4)) for i in range(8)]
                f = convert(profile, clauses if profile == "minones" else [(r, 3) for r in clauses])
                spec = window([1, 3], [2, 5], rng.choice((None, 1, 3)), rng.choice((None, 1, 2)))
                first = next(examples(f, spec), None)
                self.assertEqual(first is None, occurrence(f, spec) is None)
                doc = certificate(f, spec)
                self.assertEqual(verify(doc)["exists"], first is not None)
                if first:
                    lie = deepcopy(doc)
                    lie["query"]["exists"] = False
                    lie.update(witness=None, price="1", patch=None, output=f.data())
                    self.assertRaises(ValueError, verify, lie)

    def test_session_and_strategy_share_guards(self):
        s = Session()
        s.execute("config experiments/vcsp/minority.json")
        s.execute("search")
        s.execute("window 1 1 3 4 * *")
        s.execute("no-window 3 3 6 8 * 2")
        s.execute("store guarded")
        self.assertEqual(verify(bundle(s.entries))["status"], "verified")
        self.assertFalse(applicable(s.entries[0], load_instance("weighted", FIX / "tails.wcnf")))
        self.assertTrue(applicable(s.entries[0], convert("weighted", [((1, 2), 1), ((-1, 3), 4), ((1,), 3)])))
        config = read(ROOT / "experiments/vcsp/windows.json")
        self.assertEqual(conditions(dict(tests=config, table=synthesize())), parse_constraints(config))
        for key, value in (("ports", 3), ("roles", [1, 22]), ("slots", [0, 3])):
            bad = deepcopy(config)
            bad[0]["window"][key] = value
            self.assertRaises(ValueError, conditions, dict(tests=bad, table=synthesize()))

    def test_indexes_against_role_enumeration(self):
        rng = Random(9201)
        circuits = synthesize()
        for _ in range(90):
            f, _ = clean(regular(rng.randint(4, 8), rng.choice((3, 4, 5)), rng))
            if not f.factors:
                continue
            for test in tests_for(WINDOWS):
                spec = test["window"]
                m = match_projection(f, circuits, spec)
                self.assertEqual(m is None, occurrence(f, spec) is None)
                if m is not None:
                    check_patch(f, m, selectors=2)
            observed = set(triples([set(map(abs, c.args)) for c in f.factors]))
            required = {
                (tuple(d["private"]), tuple(d["take"])) for d in examples(f, window([3, 3], [6, 8], dirty=2))
            }
            self.assertEqual(observed, required)

    def test_generator_and_independent_incidence_enumeration(self):
        for e in range(11):
            for i in range(e + 1):
                for reserve, cap in product((False, True), (3, 4, 5)):
                    self.assertEqual(set(inventory(e, i, reserve, cap)), set(allocations(e, i, reserve, cap)))
            for specs in ((), WINDOWS, WINDOWS[:1], WINDOWS[1:]):
                self.assertEqual(external_count(specs, e), crossings(specs, e))
                for n in range(e):
                    lo = max(4, 1 + n, 6 if n >= 2 else 0)
                    if lo <= e:
                        self.assertEqual(
                            external_uses(specs, e, 1 + n, lo), external_incidences(specs, e, 4, 1, n)
                        )
        self.assertEqual(external_uses(WINDOWS, 6, 3, 6), 3)
        self.assertEqual(external_uses(WINDOWS[:1], 6, 3, 6), 2)


class CycleTests(unittest.TestCase):
    def test_disconnected_cycles_and_leaf(self):
        rng = Random(473)
        pricing = terminal()
        for lengths in [(3,), (4,), (3, 5), (4, 6), (9,)]:
            graph = {}
            start = 0
            for n in lengths:
                for i in range(n):
                    edge = tuple(sorted((start + i, start + (i + 1) % n)))
                    graph[edge] = rng.randint(1, 17)
                start += n
            for with_leaf in (False, True):
                if with_leaf:
                    graph[start, start - 1] = 13
                stats = Counter()
                result = maximum(graph, pricing, stats, True)
                self.assertEqual(stats["pair-visits"], 1)
                self.assertEqual(len({v for e in result for v in e}), 2 * len(result))
                value = max(
                    sum(graph[e] for e in s)
                    for n in range(start // 2 + 2)
                    for s in combinations(graph, n)
                    if len({v for e in s for v in e}) == 2 * n
                )
                self.assertEqual(sum(graph[e] for e in result), value)


if __name__ == "__main__":
    unittest.main()
