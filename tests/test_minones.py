"""Min-Ones generation, independent replay and concrete budget recovery."""

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

from minones.generate import PROFILE, search
from minones.solve import Solver, clean, satisfied
from minones.weighted import solve_weighted
from verifier.v2 import MINONES_PROFILE, verify
from verifier.v2.repair import terminal, validate_blocks

ROOT = Path(__file__).resolve().parents[1]
BETA, MU = F(625, 1486), F(7611, 10000)


def oracle(clauses, old):
    """Exhaust choices of edges as subsets, independent of the C++ matching recursion."""
    vs = set(range(1, max(map(max, clauses + old)) + 1))
    rows = [set(i for i, t in enumerate(bits, 1) if t) for bits in product((0, 1), repeat=len(vs))]
    rows = [r for r in rows if all(r.intersection(c) for c in clauses + old)]
    for bits in product((-1, 0, 1), repeat=len(vs)):
        pins = tuple(v * t for v, t in enumerate(bits, 1) if t)
        on = {v for v in pins if v > 0}
        off = {-v for v in pins if v < 0}
        kept = [p for p in old if on.isdisjoint(p)]
        busy = set().union(*kept)
        if off & busy:
            continue
        free = sorted(vs - busy - on - off)
        for size in range(len(free) // 2 + 1):
            for edges in combinations(combinations(free, 2), size):
                if len(set().union(*edges)) != 2 * size:
                    continue
                cost = BETA ** len(on) * MU ** (len(kept) + size - len(old))
                mask = sum(
                    1 << j
                    for j, row in enumerate(rows)
                    if on <= row and not off & row and all(row.intersection(p) for p in edges)
                )
                if mask and cost < 1:
                    yield (pins, edges), (mask, cost)


class MinOnes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        # No expected strategies, research checkout or default certificate.
        for folder in ("minones", "profiles", "priority", "verifier"):
            shutil.copytree(
                ROOT / folder, cls.work / folder, ignore=shutil.ignore_patterns("__pycache__")
            )
        for file in ("generate_certificate_v2.py", "verify_certificate_v2.py", "maxsat_prover"):
            shutil.copy(ROOT / file, cls.work)
        cls.proof = cls.work / "generated.jsonl"
        cls.repair = cls.work / "standalone.json"
        subprocess.run(
            [
                cls.work / "maxsat_prover",
                "generate-v2",
                "--profile",
                MINONES_PROFILE,
                "--target",
                "2.3776",
                "--out",
                cls.proof,
                "--terminal-out",
                cls.repair,
            ],
            cwd=cls.work,
            check=True,
        )
        cls.rows = list(map(json.loads, cls.proof.read_bytes().splitlines()))
        cls.solver = Solver(cls.proof)

    def test_explicit_replay(self):
        def replay():
            return subprocess.run(
                [sys.executable, "verify_certificate_v2.py", self.proof, "--profile", MINONES_PROFILE],
                capture_output=True,
                cwd=self.work,
            )

        result = replay()
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(
            (report["origin"], report["status"], report["open"]), ("synthesized", "conditional", 0)
        )
        self.assertFalse(report["sat_oracle"])
        self.assertIn("coupled (five branches)", report["manual"])
        self.assertEqual(report["terminal"]["transitions"], 82)
        self.assertEqual(report["terminal"]["targets"], 17)
        self.assertEqual(json.loads(self.repair.read_bytes()), self.rows[-2])
        original = self.proof.read_bytes()
        (self.work / "certificate.json").write_bytes(original)
        try:
            self.proof.write_bytes(original.splitlines()[0])
            self.assertNotEqual(replay().returncode, 0)
        finally:
            self.proof.write_bytes(original)

    def test_candidates_and_optima(self):
        cases = json.loads(PROFILE.read_text())["cases"]
        tables = search(ROOT / "maxsat_prover", cases, BETA, MU)
        p = BETA / MU
        expected = {
            "marked-1": p + BETA,
            "marked-2": p + p * p + p * p * BETA,
            "overlap-1": BETA + MU**2,
            "overlap-2": MU + BETA**2,
            "trigger-free": MU,
            "trigger-marked": p * (1 + BETA),
        }
        for name, (clauses, old) in cases.items():
            table = tables[name]
            actual = {
                (tuple(pins), tuple(map(tuple, pairs))): (int(mask, 2), F(*price))
                for (pins, pairs), mask, price in table["candidates"]
            }
            self.assertEqual(len(actual), len(table["candidates"]))
            self.assertEqual(actual, dict(oracle(clauses, old)), name)
            self.assertEqual(F(*table["cost"]), expected[name], name)
        report, _ = verify(map(json.dumps, self.rows), MINONES_PROFILE)
        for name, cost in expected.items():
            guard = 3 * BETA if name.startswith("trigger") else 1
            self.assertEqual(F(report["costs"][name]), cost * guard)

    def test_corruption(self):
        def reject(idx, field, value, reason):
            rows = deepcopy(self.rows)
            rows[idx][field] = value
            with self.assertRaisesRegex(ValueError, reason):
                verify(map(json.dumps, rows), MINONES_PROFILE)

        reject(0, "priority", list(reversed(self.rows[0]["priority"])), "dispatcher")
        reject(1, "actions", [[[-1], []]], "broken mark")
        reject(2, "actions", [[[1], [[3, 4]]]], "third marked")
        reject(3, "actions", [[[], [[2, 3], [2, 5]]]], "occupied endpoint")
        reject(3, "actions", [[[], []]], "no progress")
        reject(4, "actions", self.rows[4]["actions"][:-1], "uncovered row")
        reject(5, "cost", str(MU * BETA), "wrong local price")
        reject(7, "actions", self.rows[7]["actions"][:-1], "manual coupled")
        reject(8, "packet", dict(self.rows[8]["packet"], size="2"), "packet lemma")
        doc = deepcopy(self.rows[-2])
        doc["policy"]["CHH"][1] = [["*0*", "1/100"]]
        with self.assertRaises(ValueError):
            terminal(doc, BETA, MU)
        doc = deepcopy(self.rows[-2])
        s = F(doc["negative"]["P"])
        prob = (BETA / MU - s) / (1 - s)
        doc["orders"]["PP"] = [["01", str(prob)], ["10", str(1 - prob)]]
        with self.assertRaisesRegex(ValueError, "mean coverage"):
            terminal(doc, BETA, MU)

    def test_dispatch(self):
        def rule(rows, pairs=()):
            branches, _ = self.solver.split_triples(clean([*rows, *pairs]), set(pairs))
            return branches[0][-1]

        self.assertEqual(rule([(1, 2, 3), (2, 5, 6)], [(1, 4), (5, 7), (6, 8)]), "marked-2")
        self.assertEqual(rule([(1, 2, 3)], [(1, 4)]), "marked-1")
        self.assertEqual(rule([(1, 2, 3), (1, 4, 5)]), "overlap-1")
        self.assertEqual(rule([(1, 2, 3), (1, 2, 5)]), "overlap-2")
        self.assertEqual(
            rule([(1, 2, 3), (-1, 4, 6), (-2, 4, 7), (-3, 5, 8)], [(4, 5)]), "trigger-marked"
        )
        self.assertEqual(rule([(1, 2, 3), (-1, 4, 6), (-2, 4, 7), (-3, 5, 8)]), "trigger-free")
        joint = [(1, 2, 3), (4, 5, 6), (-2, 3, 7), (-3, 2, 8), (-5, 6, 7), (-6, 5, 8), (-1, -4, 2)]
        self.assertEqual(rule(joint), "coupled")
        self.assertEqual(
            [x for x, _ in self.solver.split_triples(clean(joint[:-1]), set())[1]], ["CHH", "CHH"]
        )
        self.assertEqual(
            self.solver.split_triples(clean([(1, 2, 3), (1, 2)]), {(1, 2)})[1], (("PP", (1, 2)),)
        )
        blocks = self.solver.split_triples(clean(joint[:-1]), set())[1]
        with self.assertRaisesRegex(ValueError, "unprocessed coupled"):
            validate_blocks(clean(joint), set(), blocks)
        with self.assertRaisesRegex(ValueError, "critical witnesses"):
            validate_blocks(clean(joint[:2]), set(), blocks)
        for k in range(5):
            self.compare(joint, k)

    def test_packets(self):
        for types in product(("PP", "CHH", "LHM"), repeat=2):
            cover = self.solver.packet_cover(types)
            for target in product(*(range(2 ** len(t) - 1) for t in types)):
                self.assertTrue(
                    any(
                        price
                        * prod(
                            self.solver.local_scores(t, o)[i] for t, o, i in zip(types, orders, target)
                        )
                        >= 1
                        for orders, price in cover
                    )
                )

    def compare(self, rows, k, costs=None):
        vs = sorted({abs(v) for row in rows for v in row})

        def valid(answer):
            return sum((costs or {}).get(v, 1) for v in answer) <= k and satisfied(rows, answer)

        expected = any(valid(set(xs)) for i in range(len(vs) + 1) for xs in combinations(vs, i))
        answer = (
            self.solver.solve(rows, k) if costs is None else solve_weighted(self.solver, rows, costs, k)
        )
        self.assertEqual(answer is not None, expected, (rows, k, costs))
        if answer is not None:
            self.assertTrue(answer <= set(vs) and valid(answer))

    def test_exhaustive(self):
        self.compare([], 0)
        self.compare([()], 0)
        self.compare([(1,)], 0)
        self.compare([(-1,)], 0)
        self.compare([(1, 2, 3), (1, 4, 5), (-1,)], 1)
        self.compare([(1,), (2, 3)], 2, {1: 2, 2: 2, 3: 2**140})
        rng = Random(123)
        for _ in range(500):
            n = rng.randrange(1, 8)
            xs = list(range(1, n + 1))
            rows = [
                tuple(v * rng.choice((-1, 1, 1)) for v in rng.sample(xs, rng.randint(1, min(3, n))))
                for _ in range(rng.randrange(2 * n + 2))
            ]
            k = rng.randrange(n + 2)
            self.compare(rows, k)
            self.compare(rows, k, {v: rng.choice([1, 1, 2, 3, 2**128]) for v in xs})
