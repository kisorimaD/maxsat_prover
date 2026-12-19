from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import tempfile
import unittest

from priority.derive import alternatives, bound, exponent, mass
from priority.solve import BASES, ROOT, Solver, features, read_wcnf
from verifier.v2 import PRIORITY_PROFILE, verify
from verifier.v2.weighted_dispatch import effect
from verifier.v2.weighted_state import replay

FIX = ROOT / "tests/fixtures/priority"


def brute(rows):
    variables = sorted({abs(x) for c, _ in rows for x in c})
    return min(sum(w for c, w in rows if set(signs).isdisjoint(c))
               for signs in product(*[(i, -i) for i in variables]))


class WeightedState(unittest.TestCase):
    def test_cleanup(self):
        with Solver() as solver:
            big = 2**257
            for w in (big, big-1, big+1):
                f = [((1, 1), big-1), ((1,), 1), ((-1,), w), ((), 17), ((2, -2), 3)]
                self.assertEqual(solver.clean(f), (17+min(big, w), ()))
                replay(f, solver.last)
                self.assertEqual(solver.assignment(f)[0], brute(f))
            solver.clean([((1,), 2), ((2,), 1)], (2,))
            self.assertEqual(solver.last["trace"][0]["literals"], [2])
            f = [((1, 2, 3, 4), 1), ((-1, -2, 3, 4), 2), ((1, 2, -3, -4), 3)]
            self.assertEqual(solver.clean(f), (0, ()))
            replay(f, solver.last)
            solver.last["trace"][0]["matching"].pop()
            with self.assertRaisesRegex(ValueError, "invalid autarky"):
                replay(f, solver.last)

    def test_random_recovery(self):
        rng = Random(5)
        with Solver() as solver:
            for _ in range(80):
                n = rng.randrange(1, 9)
                rows = [(tuple(rng.choice((-1, 1))*rng.randint(1, n) for _ in range(rng.randrange(7))),
                         rng.randint(1, 30)) for _ in range(rng.randrange(20))]
                solver.clean(rows)
                replay(rows, solver.last)
                self.assertEqual(solver.assignment(rows)[0], brute(rows))

    def test_mode_and_unit(self):
        rows = [((-1,), 1)] + [((1, v), 1) for v in range(2, 6)]
        self.assertEqual(features(rows), (5, 0, 0, 0, 0, 0))
        self.assertEqual(features(rows[:4]), (4, 0, 1, 0, 0, 0))
        self.assertEqual(features(rows[:3]), (3, 1, 0, 1, 1, 0))
        self.assertEqual(features(rows[:2]), (2, 0, 0, 0, 0, 0))

    def test_tight(self):
        examples = [
            ("five-0", "five-singleton", 1049195, [(-5, 0, 8, 0, 0, 0), (-1, 0, 0, 0, 0, 0)]),
            ("mixed-g5", "mixed-singleton-1", 258320, [(-5, 4, -6, 0, 0, 0), (-1, 0, -1, 0, 0, 0)]),
            ("cubic-4-3", "cubic", 31683, [(-4, -3, 0, 0, 0, 0), (-3, -3, 0, 0, 0, 0)])]
        with Solver() as solver:
            for name, action, cost, expected in examples:
                f = read_wcnf(FIX / (name+".wcnf"))
                paid, f = solver.clean(f)
                self.assertEqual(paid, 0)
                rule, children = solver.step(f)
                self.assertEqual(rule, action)
                self.assertEqual([tuple(y-x for x, y in zip(features(f), features(g)))
                                  for _, g in children], expected)
                self.assertEqual(solver.assignment(f)[0], cost)
        q, _, b, *_ = BASES
        self.assertAlmostEqual(float(q**-5*b**8 + 1/q), .99999548255, places=10)
        self.assertGreater(q**-5*b**7 + 1/q, 1)

    def test_terminals(self):
        ring = [((i+1, -(1+(i+d) % 7)), i+d) for d in (1, 2) for i in range(7)]
        cover = [((i, j), i+j) for i in range(1, 4) for j in range(4, 7)]
        cover += [((-i,), 2*i) for i in range(1, 7)]
        split = cover + [(tuple((x+7 if x > 0 else x-7) for x in c), w) for c, w in ring]
        with Solver() as solver:
            for name, rows in (("binary", ring), ("cover", cover), ("split", split)):
                _, f = solver.clean(rows)
                self.assertEqual(solver.step(f)[0], name)
                self.assertEqual(solver.optimum(rows), brute(rows))


class WeightedProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.cwd = Path(tmp.name)
        # Exercise the entire public generation + replay path with neither
        # the reference checkout nor the numerical fixtures in the project.
        for folder in ("profiles", "priority", "verifier"):
            shutil.copytree(ROOT / folder, cls.cwd / folder, ignore=shutil.ignore_patterns("__pycache__"))
        for file in ("generate_certificate_v2.py", "verify_certificate_v2.py", "maxsat_prover"):
            shutil.copy(ROOT / file, cls.cwd)
        cls.command = [cls.cwd / "maxsat_prover", "generate-v2", "--profile", PRIORITY_PROFILE,
                       "--policy", cls.cwd / "profiles/weighted_priority.json", "--target"]
        cls.lines = subprocess.check_output(cls.command + ["5211/4000"], cwd=cls.cwd).splitlines()
        cls.rows = list(map(json.loads, cls.lines))

    def test_proof(self):
        report, costs = verify(self.lines, PRIORITY_PROFILE)
        self.assertEqual((report["status"], report["open"], report["q"]), ("conditional", 0, [5211, 4000]))
        self.assertFalse(report["optional_folds"])
        self.assertEqual(len(costs), 667)
        self.assertEqual(len(report["families"]), 14)
        self.assertTrue(all(lemma["nodes"] for lemma in report["lemmas"]))

    def test_insufficient_target(self):
        out, log = self.cwd / "proof", self.cwd / "open"
        out.write_bytes(b"previous")
        proc = subprocess.run(self.command + ["1.30274", "--out", out, "--unresolved", log],
                              capture_output=True, cwd=self.cwd)
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stdout, b"")
        self.assertEqual(out.read_bytes(), b"previous")
        self.assertIn("five-singleton/5/1/binary=0", [json.loads(r)["id"] for r in log.read_bytes().splitlines()])

    def test_saturated_seven_slots(self):
        # Six full triples and four lost units dominate at the reference
        # coefficient. Moving U towards one exposes the seven-triple case.
        tables = {(r["type"], r["slots"]): r["counts"] for r in self.rows if r["kind"] == "supports"}
        bases = (*BASES[:4], BASES[5], BASES[5])
        for right in range(1, 10):
            args = ("singleton-branch", 8, right, {}, 0)
            control, _ = bound(*args, tables, BASES)
            entry, value = bound(*args, tables, bases)
            self.assertEqual(control["powers"], [-8, -6, -2, -1, -4, 0])
            self.assertEqual(entry["powers"], [-8, -7, -1, -1, 0, 0])
            self.assertEqual(entry["forest"], [8, 7, 0, 0, 0, 7])
            self.assertEqual(effect(entry, *args, bases), value)
            with self.assertRaisesRegex(ValueError, "uncovered more expensive forest"):
                effect(control, *args, bases)

    def test_rejections(self):
        def reject(key, edit, reason):
            index = next(i for i, r in enumerate(self.rows) if r.get("id") == key)
            lines = self.lines.copy()
            node = json.loads(lines[index])
            edit(node)
            lines[index] = json.dumps(node)
            with self.assertRaisesRegex(ValueError, reason):
                verify(lines, PRIORITY_PROFILE)

        def swap(row):
            nodes = row["policy"]["nodes"]
            nodes[-4], nodes[-2] = nodes[-2], nodes[-4]

        reject(None, swap, "policy order")
        reject(None, lambda r: r["lemmas"].pop("large"), "unregistered lemma")
        reject("large/3/3", lambda r: r["regimes"].pop(), "large/3/3: regime split")
        reject("large/3/3", lambda r: r["effects"][0]["forest"].__setitem__(3, 1),
               "large/3/3: unjustified merger")
        reject("large/3/3", lambda r: r["effects"][0]["facts"]["unavailable"].append(0),
               "large/3/3: unsupported local fact")
        reject("large/3/9", lambda r: r["rays"].clear(), "large/3/9: unbounded drop")
        reject("large/3/9", lambda r: r.update(drops=[3, 10]), "large/3/9: case split")
        reject("five-singleton/5/1/binary=0", lambda r: r["effects"][0]["powers"].__setitem__(2, 7),
               "binary=0: wrong feature difference")
        reject("phi-2", lambda r: r["drops"].pop(), "induction phi-2")

    def test_reference(self):
        ref = json.loads((FIX / "reference.json").read_text())
        self.assertEqual(len(ref), 78)
        tables = {(r["type"], r["slots"]): r["counts"] for r in self.rows if r["kind"] == "supports"}
        nodes = {r["id"]: r for r in self.rows if r["kind"] == "branch"}
        costs = {k: Fraction(*r["cost"]) for k, r in nodes.items()}
        for r in self.rows:
            if r["kind"] == "induction":
                costs.update({f'{r["id"]}/{i}': Fraction(*v) for i, v in enumerate(r["checks"])})
        for name, entry in ref.items():
            key, expected = entry["node"], Fraction(*entry["reference"])
            if entry["comparison"] == "equal":
                self.assertEqual(costs[key], expected, name)
            elif entry["comparison"] == "tighter":
                self.assertLess(costs[key], expected, name)
            else:
                # The certificate maximizes two subcases together. Recover
                # the audit's narrower domain before comparing exact prices.
                self.assertEqual(entry["comparison"], "combined")
                row = nodes[key]
                f, obs = row["family"], row["observations"]
                left, right = row["drops"]
                facts = row["effects"][0]["facts"]
                powers = (exponent(f, left, right, dict(obs, extra=1), 0, facts, w)
                          for w in alternatives(f, left, right, obs, 0, facts, tables)
                          if left == 6 or w[1]+w[3] < 4)
                value = max(mass(BASES, tuple(p)) for p in powers)
                self.assertEqual(value + mass(BASES, tuple(row["effects"][1]["powers"])), expected, name)
                self.assertLessEqual(expected, costs[key])
