"""Native objectives, dirty boundaries and cross-profile controls."""

import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from vcsp.core import (
    INF,
    PROFILES,
    Factor,
    Formula,
    assignments,
    convert,
    load_instance,
    loads,
    read,
)
from vcsp.embedding import inspect, instantiate, matches, restore
from vcsp.library import apply_tree, bundle, compose, entry
from vcsp.local import cover, reprice, synthesize
from vcsp.pairs import canonical, catalog, degrees, matrices, orient
from vcsp.pattern import RULE, action, exposed, grouped, head_template, template
from vcsp.session import Session, run_local
from vcsp.transfer import summary, transfer
from verifier.vcsp.dispatch import verify
from verifier.vcsp.local import analyze, boundary, project

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/fixtures"
CONFIG = ROOT / "experiments/vcsp"


class NativeTests(unittest.TestCase):
    def test_all_assignments_and_restriction(self):
        random = Random(87)
        for profile in PROFILES:
            for i in range(35):
                rows = []
                for _ in range(i % 12):
                    body = tuple(random.choice([1, 2, 3, -1, -2, -3]) for _ in range(random.randint(0, 3)))
                    reward = random.randint(-5 if profile == "signed" else 1, 6)
                    rows.append(body if profile == "minones" else (body, reward))
                shift = 0 if profile == "minones" else -2
                f = convert(profile, rows, shift)
                self.assertEqual(f, Formula.parse(f.data()))
                offset, source = f.native()
                self.assertEqual(f, convert(profile, source, offset))
                values = []
                for bits in range(8):
                    yes = {j for j in (1, 2, 3) if (bits >> (j - 1)) & 1}

                    def satisfied(c):
                        return any((abs(x) in yes) == (x > 0) for x in c)

                    if profile == "minones":
                        expected = len(yes & f.variables) if all(map(satisfied, rows)) else INF
                    else:
                        reward = shift + sum(w for c, w in rows if satisfied(c))
                        expected = f.ceiling - reward
                    values.append(expected)
                    self.assertEqual(f.value(yes), expected)
                    if f.variables:
                        name = min(f.variables)
                        g = f.restrict([name if name in yes else -name])
                        lost = len((yes & f.variables) - g.variables - {name}) if profile == "minones" else 0
                        self.assertEqual(g.value(yes) + lost, expected)
                self.assertEqual(f.optimum()[0], min(values))

    def test_negative_shift_empty_hard_and_shared_name(self):
        f = convert("signed", [((), -7), ((1, -1), -5), ((1,), 4)], 8)
        self.assertEqual(f.answer({1})["reward"], 7)
        g = f.data()
        g["ceiling"] += 1
        self.assertNotEqual(Formula.parse(g).native(), f.native())
        g = convert("minones", [[1, 1], [1, -2], [1, 3]])
        self.assertEqual(g.restrict([1]).offset, 1)
        self.assertIsNone(g.answer({1}, 0))
        self.assertEqual(g.answer({1}, 1)["remaining"], 0)
        self.assertEqual(convert("minones", [()]).optimum()[0], INF)
        self.assertEqual(convert("minones", [[-1], [1]]).optimum()[0], INF)
        self.assertEqual(convert("weighted", [((), 10**50)]).value(set()), 10**50)

    def test_table_index_with_negative_literals(self):
        f = Formula("signed", (Factor("table", (-4, 1, -6), list(range(7)) + [None]),))
        for pins in ([1], [-4], [-6, 1], [-6, -4, 1]):
            g = f.restrict(pins)
            self.assertEqual(Formula.parse(g.data()), g)
            for x in assignments(g.variables):
                self.assertEqual(g.value(x), f.value(x | {v for v in pins if v > 0}))
        self.assertEqual(Factor("or", (), "5/3").at(set()), Fraction(5, 3))
        self.assertEqual(Factor("and", ()).at(set()), 0)
        self.assertRaises(ValueError, Factor, "table", (1, -1), [1, 2, 3, 4])

    def test_readers_and_invalid_input(self):
        from minones.solve import read_cnf
        from priority.solve import read_wcnf
        from signed.conditions import as_signed, read_gates

        plan = read(CONFIG / "plan.json")
        for p in PROFILES:
            path = ROOT / plan["fixtures"][p]
            f = load_instance(p, path)
            if p == "weighted":
                self.assertEqual(f, convert(p, read_wcnf(path)))
            elif p == "signed":
                signed = as_signed(read_gates(path))
                self.assertEqual(f, convert(p, signed.rows(), signed.shift))
            else:
                self.assertEqual(f, convert(p, read_cnf(path)))
        with TemporaryDirectory() as d:
            path = Path(d) / "input"
            for p, text in [
                ("minones", "p cnf 3 2\n1 2 0"),
                ("minones", "p cnf 1 1\n2 0"),
                ("signed", "p gates 1 1\nor -3 1 0"),
                ("weighted", "1 1 2 3"),
                ("weighted", "p wcnf 3 1\n0 0"),
                ("weighted", "p wcnf 1 1\n3 2 0"),
            ]:
                path.write_text(text)
                self.assertRaises(ValueError, load_instance, p, path)
        for s in ('{"m":1,"m":2}', "1.2", "NaN"):
            self.assertRaises(ValueError, loads, s)
        self.assertRaises(ValueError, convert, "minones", [[1, 2, 3, 4]])
        self.assertRaises(ValueError, convert, "weighted", [((1,), -2)])


class PatternTests(unittest.TestCase):
    def test_shared_tail_and_exposure(self):
        p = template("weighted", [["or", [1], "t"], ["or", [-1], "t"]], [1], widths={"t": [1, 2]})
        a = action(p, keep=[], emit=[["or", [], [0, 1]]])
        self.assertTrue(analyze(p, [a])["equivalent"])
        self.assertEqual(len(list(boundary(p))), 2)
        q = exposed(p, 0, 2, residual=False)
        self.assertEqual(q["rows"], [["or", [1, 2], None], ["or", [-1, 2], None]])
        self.assertRaises(ValueError, exposed, p, 0, -1)
        q = deepcopy(p)
        q["tails"]["t"] = [0, 0]
        self.assertEqual(len(list(boundary(q))), 1)
        self.assertRaises(ValueError, exposed, q, 0, 2)
        for bodies, allowed in [
            ([[1, 4, 5], [-1, 5, 4]], True),
            ([[1, 4, 5], [-1, 4]], False),
            ([[1], [-1]], False),
            ([[1, 4], [-1, 4], [1, -2]], False),
            ([[1, -1], [1, -1]], False),
        ]:
            f = convert("weighted", [(r, 1) for r in bodies])
            self.assertEqual(bool(list(matches(f, p))), allowed)
        self.assertRaises(
            ValueError, template, "signed", [["or", [1], "t"], ["and", [-1], "t"]], [1], widths={"t": [1, 2]}
        )

    def test_common_signs_dirty_overlapping_tails(self):
        heads = ("++", "+-", "-+", "--")
        p = head_template("weighted", heads)
        a = action(p, keep=[], emit=[["or", [], list(range(4))]])
        self.assertEqual(analyze(p, [a])["rows"], 16)
        f = convert(
            "weighted",
            [((1, 2, 3), 9), ((1, -2, 3, 4), 4), ((-1, 2, 4), 12), ((-1, -2, 3, 5), 3), ((-3, 4), 5)],
        )
        m = dict(positions=list(range(4)), roles=[1, 2])
        g = instantiate(f, p, a, m)
        for ports in assignments([3, 4, 5]):
            self.assertEqual(g.value(ports), min(f.value(ports | v) for v in assignments([1, 2])))
            self.assertEqual(f.value(restore(f, p, a, m, ports)), g.value(ports))
        other = head_template("minones", heads)
        result = analyze(other, [a])
        self.assertFalse(result["equivalent"])
        self.assertFalse(result["admissible"])
        self.assertRaises(ValueError, inspect, f, p, dict(positions=list(range(4)), roles=[1, 1]))
        self.assertRaises(ValueError, analyze, p, [action(p, emit=[["or", [], [0]]])])

    def test_essential_alternatives_and_independent_weights(self):
        for name in ("minority", "mixed", "coupled"):
            cfg = read(CONFIG / (name + ".json"))
            result = run_local(cfg)
            rule = result["rule"]
            p, arms = rule["pattern"], rule["actions"]
            self.assertEqual(verify(rule)["status"], "verified")
            for i in range(len(arms)):
                cut = arms[:i] + arms[i + 1 :]
                failed = analyze(p, cut)
                self.assertFalse(failed["equivalent"])
                c = failed["witness"]
                self.assertNotEqual(c["before"], c["after"])
                if p["weights"] == "*":
                    numeric = dict(p, weights=c["weights"])
                    left = project(numeric, None, set(c["ports"]), c["tails"])
                    right = min(project(numeric, a, set(c["ports"]), c["tails"]) for a in cut)
                    self.assertEqual((left, right), (c["before"], c["after"]))
            if name == "coupled":
                self.assertEqual(result["ranking"]["sum"], "12914210503/13125517024")
                self.assertEqual((len(arms), result["verification"]["rows"]), (5, 32768))
                cfg["grammar"]["max_pins"] = 2
                self.assertEqual(run_local(cfg)["ranking"]["sum"], "12611/11888")
            elif name == "minority":
                self.assertEqual({tuple(a["pin"]) for a in arms}, {(1,), (-1, -2)})
                self.assertEqual(result["ranking"]["deltas"], [[-3, 0], [-2, 0]])
                self.assertEqual(reprice(p, arms, "3/2", 1, [-2])["sum"], "20/27")

    def test_hard_bitset_agrees_with_public_enumeration(self):
        rng = Random(44)
        for _ in range(60):
            rows = [
                ["or", [rng.choice([1, -1]), rng.choice([2, -2])], "a"],
                ["or", [rng.choice([2, -2]), 3], "b"],
            ]
            p = template("minones", rows, [], widths={"a": [0, 1], "b": [0, rng.randrange(2)]})
            arms = [
                action(p, [v], keep=[i for i in (0, 1) if rng.randrange(2)])
                for v in rng.sample([-1, 1, 2, -2, 3], 3)
            ]
            result = analyze(p, arms)
            for i, (ports, tails) in enumerate(boundary(p), 1):
                lhs = project(p, None, ports, tails)
                rhs = min(project(p, a, ports, tails) for a in arms)
                if lhs != rhs:
                    self.assertFalse(result["equivalent"])
                    self.assertEqual(result["witness"]["ports"], sorted(ports))
                    self.assertEqual(result["witness"]["tails"], tails)
                    break
            else:
                self.assertTrue(result["equivalent"])
            self.assertEqual(result["rows"], i)

    def test_integer_cover_fallback(self):
        rng = Random(77)
        for n in range(2, 10):
            rows = [rng.randint(1, (1 << n) - 1) for _ in range(1, 8)]
            costs = [Fraction(rng.randint(1, 30) * 10**25, 1 + rng.randrange(30)) for _ in range(n)]
            expected = min(
                sum(w for i, w in enumerate(costs) if mask >> i & 1)
                for mask in range(1 << n)
                if all(r & mask for r in rows)
            )
            indices = cover(rows, costs)
            self.assertEqual(sum(costs[j] for j in indices), expected)
            self.assertEqual(cover(rows, costs, native=False), indices)

    def test_equal_price_ties_without_a_compiler(self):
        # A later candidate's list of covered rows can come first.
        for rows, costs, result in (
            ([3, 6, 5], [1, 1, 1], [1, 0]),
            ([3, 5], [2, 1, 1], [1, 2]),
            ([7], [2, 1, 1], [1]),
        ):
            for native in (True, False):
                self.assertEqual(cover(rows, costs, native=native), result)
        rng = Random(501)
        for _ in range(40):
            rows = [rng.randint(1, 255) for _ in range(rng.randint(1, 16))]
            costs = [Fraction(rng.randint(1, 4), 3) for _ in range(8)]
            self.assertEqual(cover(rows, costs), cover(rows, costs, native=False))

    def test_no_cover_gives_open_witness(self):
        config = read(CONFIG / "minority.json")
        config["grammar"]["literals"] = [1]
        result = synthesize(**config)
        self.assertIn("ports", result["open"])
        self.assertNotIn("rule", result)


class CatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = catalog()

    def test_domain_and_equivariance(self):
        import fold_synth

        check = verify(self.catalog)
        self.assertEqual((check["classes"], check["reductions"]), (228, 99))
        self.assertEqual(self.catalog, fold_synth.catalog())
        self.assertEqual(len(list(matrices())), 228)
        rng = Random(31)
        for key, rule in self.catalog["rules"].items():
            rows = key.split()
            low, high = degrees(rows)
            self.assertTrue(3 <= low <= high <= 5)
            changed = orient([r[::-1] for r in rows], rng.choice(["+-", "--", "-+", "++"]))
            rng.shuffle(changed)
            recovered, order, signs, positions = canonical(changed)
            self.assertEqual(key, recovered)
            self.assertEqual(rows, orient(["".join(changed[t][i] for i in order) for t in positions], signs))
            if rule["minimum"] >= len(rows):
                continue
            p = head_template("weighted", rows)
            a = grouped(p, rule)
            self.assertTrue(analyze(p, [a])["equivalent"])
            # Restore several nonuniform, non-disjoint assignments per class.
            body = [(args + [3 + i % 3, 6], 7 * i + 2) for i, (_, args, _) in enumerate(p["rows"])]
            f = convert("weighted", body)
            match = dict(positions=list(range(len(body))), roles=[1, 2])
            g = instantiate(f, p, a, match)
            for x in assignments([3, 4, 5]):
                old = min(f.value(x | y) for y in assignments([1, 2]))
                value, child = min(
                    ((g.value(x | y), x | y) for y in assignments(g.variables - f.variables)),
                    key=lambda a: a[0],
                )
                self.assertEqual(value, old)
                self.assertEqual(f.value(restore(f, p, a, match, child)), old)
        self.assertNotEqual(
            canonical(["++", "++", "++"], flips=False)[0], canonical(["--", "--", "--"], flips=False)[0]
        )
        bad = deepcopy(self.catalog)
        next(iter(bad["rules"].values()))["minimum"] += 1
        self.assertRaises(ValueError, verify, bad)

    def test_transfers_and_corruption(self):
        doc = transfer(self.catalog)
        result = summary(doc["cases"])
        self.assertEqual((result["rows"], len(doc["cases"])), (24128, 396))
        for kind, a, b in [("fold", 60, 75), ("deletion", 85, 240), ("either", 90, 245)]:
            self.assertEqual(result[kind], dict(classes=a, trials=b))
        self.assertEqual(sum("->" in key for key in result), 6)
        self.assertEqual(verify(doc)["comparisons"], 6507)
        self.assertTrue(
            any(
                row.get("reject") == "tail-type"
                for case in doc["cases"]
                for row in case["trials"]["signed"].values()
            )
        )
        failed = next(
            row
            for case in doc["cases"]
            for row in case["trials"]["signed"].values()
            if row.get("reject") == "cost"
        )
        failed["mask"] += 1
        self.assertRaises(ValueError, verify, doc)
        failed["mask"] -= 1
        doc["cases"].append(doc["cases"][0])
        self.assertRaises(ValueError, verify, doc)


class LibraryTests(unittest.TestCase):
    def test_interactive_draft_resume_and_transfer(self):
        with TemporaryDirectory() as d:
            s = Session()
            for line in (
                "config " + str(CONFIG / "open.json"),
                "expose 3 2",
                "outside -2",
                "absent 1 0",
                "branch 1",
            ):
                s.execute(line)
            self.assertEqual(s.execute("store split")["status"], "incomplete")
            path = str(Path(d) / "lib.json")
            s.execute("save " + path)
            self.assertEqual(verify(read(path))["open"], 1)
            s = Session()
            s.execute("use " + path)
            s.execute("select split")
            info = s.execute("extend 2")
            self.assertEqual(info["fixed"], 1)
            self.assertEqual(s.execute("store split")["status"], "verified")
            s.execute("save " + path)
            original = read(path)
            s = Session()
            s.execute("use " + path)
            s.execute("select split")
            self.assertEqual(s.execute("price 13/10")["sum"], "2300/2197")
            self.assertEqual(s.execute("price 3/2")["sum"], "20/27")
            self.assertTrue(s.execute("transfer signed")["equivalent"])
            s.execute("assume custom hypothesis")
            self.assertEqual(s.execute("store signed")["status"], "incomplete")
            s.execute("unassume")
            self.assertEqual(s.execute("store signed")["status"], "verified")
            self.assertEqual(len(s.entries), 2)
            self.assertEqual(original["entries"][0], s.entries[0])
            self.assertRaises(ValueError, s.execute, "store signed")
            original["entries"][0]["ranking_effects"][0][0] -= 1
            self.assertRaises(ValueError, verify, original)

    def test_composition_rechecks_bindings_after_every_arm(self):
        config = read(CONFIG / "minority.json")
        rule = run_local(config)["rule"]
        doc = bundle([entry("port", rule, [-2])])
        f = load_instance("weighted", FIX / "vcsp/ports.wcnf")
        composition, stats = compose(f, doc, {"m": "3/2"}, depth=2)
        report = verify(composition)
        self.assertFalse(stats["truncated"])
        self.assertEqual(report["leaves"], 4)
        self.assertEqual(report["price"], stats["price"])
        answer, model = apply_tree(composition, Formula.optimum)
        self.assertEqual(f.value(model), answer)
        self.assertEqual(f.optimum()[0], answer)
        for change in (
            lambda d: d["tree"]["children"].pop(),
            lambda d: d["tree"]["match"].update(roles=[1, 1]),
            lambda d: d["tree"]["children"][0].update(state=d["tree"]["state"]),
            lambda d: d["library"]["entries"][0].update(
                tests=[dict(probe=["variable", 1, None], arity=2, limit=0, exists=True)]
            ),
        ):
            broken = deepcopy(composition)
            change(broken)
            self.assertRaises(ValueError, verify, broken)
        short, info = compose(f, doc, {"m": "3/2"}, depth=3, force=True, limit=1)
        self.assertTrue(info["truncated"])
        self.assertEqual(verify(short)["scope"], "one-instance")

    def test_expensive_prefix_paid_by_two_local_projections(self):
        def rule(p, alternatives):
            return dict(format=RULE, pattern=p, actions=alternatives)

        split = template("weighted", [["or", [1], "t"]], [], widths={"t": [1, None]})
        remove = template("weighted", [["or", [1], None]], [1])
        lib = bundle(
            [
                entry("choose", rule(split, [action(split, [i]) for i in (1, -1)])),
                entry("settle", rule(remove, [action(remove, keep=[])])),
            ]
        )
        f = convert("weighted", [([1, 2], 7), ([-1, 2], 6)])
        point = {"m": "3/2"}
        first = compose(f, lib, point, depth=1, force=True)[0]
        self.assertGreater(Fraction(verify(first)["price"]), 1)
        both = compose(f, lib, point, depth=2)[0]
        self.assertEqual(verify(both)["price"], "8/9")
        self.assertEqual(apply_tree(both, Formula.optimum)[0], 0)

    def test_alias_charged_once(self):
        p = template("minones", [["or", [1], None], ["or", [2], None]], [])
        a = action(p, [1, 2])
        f = convert("minones", [(7,), (7,)])
        m = next(matches(f, p))
        self.assertEqual(m["roles"], [7, 7])
        self.assertEqual(instantiate(f, p, a, m).offset, 1)
        self.assertRaises(ValueError, instantiate, f, p, action(p, [1, -2]), m)
        # A private charge may never be merged into a public port.
        self.assertRaises(ValueError, inspect, f, dict(p, private=[1]), m)


if __name__ == "__main__":
    unittest.main()
