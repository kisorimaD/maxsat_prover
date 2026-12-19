"""Negative local tests, individually and in combination."""

import unittest
from copy import deepcopy
from itertools import product
from pathlib import Path
from random import Random

from vcsp.boundary import alternatives, certificate
from vcsp.core import convert, load_instance, read
from vcsp.packing import WINDOWS, external_count, external_uses
from vcsp.pattern import window_key
from vcsp.windows import parse_constraints, tests_for, window
from verifier.vcsp.boundary import minima
from verifier.vcsp.bounds import classes, possibilities
from verifier.vcsp.dispatch import verify
from verifier.vcsp.packing import crossings, external_incidences

ROOT = Path(__file__).resolve().parents[1]
BLOCK = window((3, 3), (6, 8))


def trial(tests, r0, r1, m0, m1, p, d):
    """Exhaust even dominated and uninteresting pairs on the small test grid."""
    pairs = set()
    for r in range(r0, r1 + 1):
        for m in range(m0, m1 + 1):
            for x, y in product(range(7), range(m + 1)):
                if bool(x) != bool(y) or p is not None and x > p or d is not None and y > d:
                    continue
                if any(
                    a <= r <= b and lo <= m <= hi and (k is None or x <= k) and (t is None or y <= t)
                    for a, b, lo, hi, k, t in tests
                ):
                    continue
                pairs.add((x, y))
    return sorted((x, y) for x, y in pairs if not any(a <= x and b <= y and a + b < x + y for a, b in pairs))


class BoundaryTests(unittest.TestCase):
    def test_disjunction_and_restriction(self):
        tests = tests_for([(3, 3, 6, 8, 1, 2)])
        doc = certificate(tests, BLOCK)
        self.assertEqual(doc["alternatives"], [[1, 3], [2, 1]])
        self.assertEqual(verify(doc)["lower"], dict(ports=1, dirty=1, incidences=2))
        used = certificate(tests, dict(BLOCK, ports=1))
        self.assertEqual(verify(used)["lower"], dict(ports=1, dirty=3, incidences=3))
        impossible = verify(certificate(tests, dict(BLOCK, ports=1, dirty=2)))
        self.assertTrue(impossible["excluded"])
        self.assertIsNone(impossible["lower"])
        free = verify(certificate(tests, dict(BLOCK, roles=[2, 3])))
        self.assertEqual(free["lower"]["incidences"], 0)

    def test_several_tests_cover_a_size_interval(self):
        tests = tests_for([(1, 3, 6, 7, None, 2), (3, 4, 8, 8, 2, None)])
        doc = certificate(tests, BLOCK)
        self.assertEqual(verify(doc)["lower"]["incidences"], 3)
        keys = parse_constraints(tests)
        self.assertEqual(external_uses(keys, 8, 3, 6), 3)
        self.assertEqual(external_incidences(keys, 8, 5, 1, 2), 3)
        for test in tests:
            self.assertEqual(verify(certificate([test], BLOCK))["lower"]["incidences"], 0)
        # Separate guards by number of roles. The parent injection lets
        # us ignore requests for more roles than occupied positions.
        specs = ((1, 3, 3, 8, 1, None), (4, 8, 4, 8, 1, None))
        self.assertEqual(crossings(specs, 8), 2)
        self.assertEqual(external_count(specs, 8), 2)
        self.assertEqual(external_count(specs, 9), 0)

    def test_completing_a_partial_neighbourhood(self):
        # One nonretired binary slot can explain one of two external
        # names. A long slot could explain both, but is still a single
        # dirty slot when that second guard has also been checked.
        for specs, tail, expected in (
            (WINDOWS[:1], 2, 1),
            (WINDOWS[:1], 3, 0),
            (WINDOWS, 2, 2),
            (WINDOWS, 3, 2),
        ):
            self.assertEqual(external_uses(specs, 6, 3, 6, 1, tail > 2), expected)
            self.assertEqual(external_incidences(specs, 6, 5, 1, 2, (tail,)), expected)

    def test_real_and_missing_premises(self):
        tests = read(ROOT / "experiments/vcsp/windows.json")
        f = load_instance("weighted", ROOT / "tests/fixtures/vcsp/port4.wcnf")
        doc = certificate(tests, BLOCK, f)
        report = verify(doc)
        self.assertTrue(report["applies_to_sample"])
        self.assertEqual(report["lower"], dict(ports=2, dirty=3, incidences=3))
        for profile in ("weighted", "signed", "minones"):
            rows = [[1, 2], [-1], [-2], [3, 4]]
            f = convert(profile, rows if profile == "minones" else [(r, 1) for r in rows])
            proof = certificate(tests, BLOCK, f)
            self.assertFalse(verify(proof)["applies_to_sample"])
            proof["sample"]["matches"][0] = None
            self.assertRaises(ValueError, verify, proof)
        for mutate in (
            lambda d: d["tests"][0].update(exists=True),
            lambda d: d["alternatives"].pop(),
            lambda d: d["lower"].update(ports=True),
            lambda d: d["tests"].pop(),
            lambda d: d["block"].update(slots=[5, 8]),
            lambda d: d["sample"]["matches"].pop(),
            lambda d: d["sample"]["matches"].__setitem__(0, dict(private=[1], take=[2, 5])),
        ):
            broken = deepcopy(doc)
            mutate(broken)
            self.assertRaises(ValueError, verify, broken)
        self.assertRaises(ValueError, verify, doc, "weighted")

    def test_a_five_star_cannot_lose_two_triples_at_that_price(self):
        # The three full supports occupy six positions including the
        # centre's private unit. Two external incidences are insufficient.
        key = (4, 1, -1, 2, 0)

        def effects(tests):
            return possibilities(
                key,
                classes(8)[key],
                True,
                False,
                5,
                False,
                True,
                "low_units",
                True,
                extended=True,
                contact=(1, "free"),
                marked=True,
                windows=tests,
            )

        bad = (-6, -2, 0, 2)
        self.assertIn(bad, effects(WINDOWS[:1]))
        self.assertNotIn(bad, effects(WINDOWS))
        self.assertIn((-6, -2, 0, 3), effects(WINDOWS))

    def test_extreme_cardinality_and_empty_cover(self):
        n = 10**80
        block = window((1, 2), (1, n))
        tests = tests_for([(1, 2, 1, n, n, None)])
        self.assertEqual(verify(certificate(tests, block))["lower"]["ports"], n + 1)
        self.assertEqual(verify(certificate([], block))["lower"]["incidences"], 0)
        tests[0]["window"]["ports"] = None
        self.assertTrue(verify(certificate(tests, block))["excluded"])

    def test_differential_finite_enumeration(self):
        rng = Random(501)

        def spec():
            rs = sorted(rng.choices(range(1, 5), k=2))
            ms = sorted(rng.choices(range(1, 8), k=2))
            return window(rs, ms, rng.choice([None, 0, 1, 2, 4]), rng.choice([None, 0, 2, 5]))

        for _ in range(1200):
            keys = tuple(window_key(spec()) for _ in range(rng.randrange(9)))
            limits = window_key(spec())
            raw = trial(keys, *limits)
            self.assertEqual(list(alternatives(keys, *limits)), raw)
            self.assertEqual(minima(keys, *limits), raw)
