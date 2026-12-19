"""From explicit occurrences to uniform bounds on their creation and loss."""

import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from random import Random

from vcsp.core import convert, load_instance, read
from vcsp.counts import Scores
from vcsp.embedding import instantiate
from vcsp.impact import certificate
from vcsp.library import apply_tree, bundle, compose, entry, projection, unpack
from vcsp.pattern import RULE, action, template
from vcsp.windows import window
from verifier.vcsp.counts import left
from verifier.vcsp.dispatch import verify
from verifier.vcsp.impact import lower

ROOT = Path(__file__).resolve().parents[1]
POINT = {"m": "4/3", "singles": {"base": "9/10", "of": "single", "mode": "supports"}}


def observe(name, p, outside=()):
    return dict(id=name, origin="manual", pattern=p, outside=list(outside))


def fixed(name, p, actions, tests=(), outside=()):
    return entry(name, dict(format=RULE, pattern=p, actions=actions), outside, tests)


def contacts():
    doc = read(ROOT / "experiments/vcsp/observations.json")
    p = doc["entries"][1]["pattern"]
    doc["entries"].append(fixed("split", p, [action(p, [v]) for v in (1, -1)]))
    return doc


def pair(private=True, width=0):
    p = template(
        "weighted",
        [["or", [1], "a"], ["or", [-1], "b"]],
        [1] if private else [],
        widths={"a": [width, None], "b": [width, None]},
    )
    return p


def check_instance(test, doc, f, match):
    """Compare every predicted endpoint, including non-worst branches."""
    scores = Scores(f, doc["library"]["entries"], doc["point"])
    item = doc["library"]["entries"][-1]
    rule = item["rule"]
    for a, arm in zip(rule["actions"], doc["steps"][-1]["arms"], strict=True):
        child = instantiate(f, rule["pattern"], a, match, item["outside"])
        claim = arm["claim"]
        outputs = len(child.factors)
        extra = claim["m"] + len(f.factors) - outputs
        test.assertGreaterEqual(extra, 0)
        # For a negative slope, using all extra removals (including
        # unexpectedly empty local outputs) weakens the lower bound.
        old = scores.counts(f)
        new = scores.counts(child)
        for key, b in claim["bounds"].items():
            before = old[key]["value"]
            after = new[key]["value"]
            lo, hi = b["parent"]
            test.assertGreaterEqual(before, lo)
            if hi is not None:
                test.assertLessEqual(before, hi)
            left_limit = lower(b, extra)
            if left_limit is not None:
                test.assertGreaterEqual(after - before, left_limit)
            if b["upper"] is not None:
                test.assertLessEqual(after - before, b["upper"])
        if "price" in claim:
            test.assertLessEqual(scores.price(f, child), Fraction(claim["price"]))


class ImpactTests(unittest.TestCase):
    def test_public_pins_and_unbounded_exterior(self):
        library = contacts()
        self.assertEqual(verify(certificate(library, {"m": "4/3"}))["rules"]["split"]["price"], "9/8")
        proof = certificate(library, POINT)
        report = verify(proof)
        self.assertEqual(report["scope"], "implication")
        self.assertEqual(report["rules"]["split"], dict(price="729/800", improves=True))
        self.assertRaises(ValueError, verify, proof, "weighted")
        f = load_instance("weighted", ROOT / "tests/fixtures/vcsp/contact.wcnf")
        tree, info = compose(f, proof, POINT, depth=1)
        self.assertEqual(verify(tree)["price"], "2187/3200")
        self.assertEqual(info["explored"], 8)
        self.assertEqual(apply_tree(tree, lambda x: x.optimum())[0], f.optimum()[0])
        base = f.native()[1]
        for n in (0, 1, 7, 32):
            rows = base + [((1,), 5), ((-1,), 7)] * n + [(tuple(range(1, 2 + n)), 1)]
            check_instance(
                self, proof, convert("weighted", rows), dict(roles=[1, 2, 3, 4, 5], positions=[0, 1, 2, 3])
            )
        for mutate in (
            lambda a: a[0]["packing"]["singles"]["new"].pop(),
            lambda a: a[0]["packing"]["singles"]["new"][0].update(positions=[5]),
            lambda a: a[0]["packing"]["singles"]["new"][0].update(roles=[1]),
            lambda a: a[0]["packing"]["singles"]["new"].append(a[0]["packing"]["singles"]["new"][0]),
            lambda a: a[0]["claim"].update(price="1/2"),
            lambda a: a[0]["claim"]["bounds"]["singles"].update(slope=0),
            lambda a: a[0]["claim"].update(tail="0"),
            lambda a: a.pop(),
        ):
            broken = deepcopy(proof)
            mutate(broken["steps"][0]["arms"])
            self.assertRaises(ValueError, verify, broken)

    def test_infinite_slope_and_finite_breakpoints(self):
        cheap = deepcopy(POINT)
        cheap["singles"]["base"] = "1/2"
        proof = certificate(contacts(), cheap)
        self.assertEqual(verify(proof)["status"], "incomplete")
        self.assertRaises(ValueError, unpack, proof)
        small = deepcopy(cheap)
        small["singles"]["cap"] = 4
        limited = certificate(contacts(), small)
        self.assertEqual(verify(limited)["status"], "verified")
        branch = limited["steps"][0]["arms"][0]["claim"]
        self.assertEqual(branch["extra"], [0, 2, 4])
        self.assertEqual(branch["price"], "729/1024")
        self.assertEqual(verify(limited)["rules"]["split"]["price"], "729/512")
        doc = contacts()
        single = doc["entries"][0]
        doc["entries"][-1]["tests"] = [dict(count=left(single), mode="supports", between=[0, 0])]
        self.assertEqual(verify(certificate(doc, cheap))["rules"]["split"]["price"], "9/32")
        # A negative guard with a bound role does not imply global absence.
        doc["entries"][-1]["tests"] = [dict(**left(single), bind=[[1, 4]], exists=False)]
        self.assertEqual(verify(certificate(doc, cheap))["status"], "incomplete")
        cheap["singles"]["base"] = 2
        self.assertEqual(verify(certificate(doc, cheap))["status"], "incomplete")

    def test_untouched_support_becomes_private(self):
        for profile in ("weighted", "signed", "minones"):
            # A pure negative private literal can always be made true at zero cost.
            p = template(profile, [["or", [-1, 2], None]], [1])
            t = template(profile, [["or", [1], None]], [1])
            removed = fixed("erase", p, [action(p, keep=[])])
            lib = bundle([observe("alone", t), removed])
            proof = certificate(lib, {"m": 2, "c": {"of": "alone", "mode": "supports", "base": 2}})
            claim = proof["steps"][0]["arms"][0]["claim"]
            self.assertEqual(claim["uncovered"], 1)
            self.assertEqual(claim["bounds"]["c"]["upper"], 1)
            self.assertEqual(verify(proof)["rules"]["erase"]["price"], "1")
            rows = [[-1, 2], [2]]
            f = convert(profile, rows if profile == "minones" else [(c, 1) for c in rows])
            check_instance(self, proof, f, dict(roles=[1, 2], positions=[0]))
        p = template("weighted", [["or", [1], "d"]], [1], widths={"d": [0, None]})
        t = template("weighted", [["or", [1], None]], [1])
        lib = bundle([observe("alone", t), fixed("erase", p, [action(p, keep=[])])])
        data = {"m": 2, "c": {"of": "alone", "mode": "supports", "base": 2}}
        self.assertEqual(verify(certificate(lib, data))["status"], "incomplete")
        data["c"]["cap"] = 3
        self.assertEqual(verify(certificate(lib, data))["status"], "verified")

    def test_crossings_and_aliases_on_contractions(self):
        t = pair()
        old = observe("opposite", t)
        join = action(t, keep=[], emit=[["or", [], [0, 1]]])
        raw = {"m": "3/2", "blocks": {"of": "opposite", "mode": "disjoint", "cap": 3, "base": "2/3"}}
        rows = []
        for key, lo, hi in (("many", 2, None), ("last", 1, 1)):
            rows.append(fixed(key, t, [join], [dict(count=left(old), mode="disjoint", between=[lo, hi])]))
        doc = bundle([old] + rows)
        info = verify(certificate(doc, raw))["rules"]
        self.assertEqual([info[k]["price"] for k in ("many", "last")], ["3/2", "1"])
        raw["blocks"].update(mode="supports", cap=None)
        self.assertEqual(verify(certificate(doc, raw))["status"], "incomplete")
        # Each read-once tail is retained, even if it could be empty.
        items = [
            old,
            observe("single", template("weighted", [["or", [1], None]], [])),
            projection("around", "weighted", window((1, 2), (1, 3), dirty=1)),
            fixed("join", t, [join]),
        ]
        data = dict(
            POINT,
            blocks={"of": "opposite", "mode": "disjoint", "cap": 3, "base": 2},
            around={"of": "around", "mode": "disjoint", "cap": 4, "base": "4/3"},
        )
        proof = certificate(bundle(items), data)
        self.assertEqual(verify(proof)["status"], "verified")
        self.assertEqual(proof["steps"][-1]["arms"][0]["claim"]["uncovered"], 0)
        rng = Random(76)
        for n in range(90):

            def tail():
                return rng.choices([-4, -3, -2, 2, 3, 4], k=rng.randrange(4))

            rows = [[1] + tail(), [-1] + tail()] + [tail() for _ in range(n % 6)]
            f = convert("weighted", [(row, 1) for row in rows])
            check_instance(self, proof, f, dict(roles=[1], positions=[0, 1]))

    def test_selectors_windows_and_context_sensitive_tails(self):
        p = pair(width=1)
        # Merely rename the hidden variable to a fresh selector with
        # two opposite occurrences. The semantic rule has no rank claim.
        rename = action(p, keep=[], emit=[["or", [2], [0]], ["or", [-2], [1]]])
        spec = projection("dirty", "weighted", window((1, 1), (2, 2), dirty=2))
        lib = bundle([spec, observe("opposite", pair()), fixed("rename", p, [rename])])
        point = {
            "m": 2,
            "w": {"of": "dirty", "mode": "disjoint", "cap": 3, "base": "1/2"},
            "hits": {"of": "opposite", "mode": "disjoint", "cap": 4, "base": "3/4"},
        }
        proof = certificate(lib, point)
        self.assertEqual(verify(proof)["status"], "verified")
        packs = proof["steps"][1]["arms"][0]["packing"]
        self.assertEqual(packs["w"]["new"], [dict(roles=[2], positions=[0, 1])])
        self.assertEqual(packs["hits"]["old"], [dict(roles=[1], positions=[0, 1])])
        bad = deepcopy(proof)
        bad["steps"][1]["arms"][0]["packing"]["w"]["new"][0].update(roles=[1])
        self.assertRaises(ValueError, verify, bad)
        # No bounded external port count follows from this dirty pair.
        spec["window"]["ports"] = 2
        second = certificate(lib, point)
        self.assertFalse(second["steps"][1]["arms"][0]["packing"]["w"]["new"])
        self.assertEqual(verify(second)["status"], "verified")

    def test_shared_tail_and_unspent_layer(self):
        p = template(
            "weighted", [["or", [1, 2], "t"], ["or", [-1, 2], "t"]], [], weights="layer", widths={"t": [1, 2]}
        )
        move = action(p, keep=[], emit=[["or", [2], [0, 1]]])
        target = template("weighted", [["or", [1], "e"]], [], widths={"e": [1, 2]})
        lib = bundle([observe("gate", target), fixed("merge", p, [move])])
        proof = certificate(lib, {"m": "3/2", "gates": {"of": "gate", "mode": "supports", "base": 2}})
        claim = proof["steps"][0]["arms"][0]["claim"]
        self.assertEqual(claim["m"], 0)
        self.assertEqual(claim["bounds"]["gates"]["new"], 1)
        self.assertEqual(verify(proof)["status"], "verified")
        for a, b in ((1, 1), (2, 1), (1, 3)):
            for extra in ([3], [2, -1]):
                f = convert("weighted", [([1, 2] + extra, a), ([-1, 2] + extra, b), ([1, 3], 42)])
                check_instance(self, proof, f, dict(roles=[1, 2], positions=[0, 1]))

    def test_minones_cost_distinguishes_private_from_aliased_ports(self):
        for private, dk in (([], -1), ([1], -2), ([1, 2], -2)):
            p = template("minones", [["or", [1], None], ["or", [2], None]], private)
            lib = bundle([fixed("pay", p, [action(p, [1, 2])])])
            doc = certificate(lib, {"k": 2})
            self.assertEqual(doc["steps"][0]["arms"][0]["claim"]["k"], dk)
            self.assertEqual(verify(doc)["rules"]["pay"]["price"], str(Fraction(2) ** dk))
            for z in [1, 2] if not private else [2]:
                f = convert("minones", [[1], [z]])
                check_instance(self, doc, f, dict(roles=[1, z], positions=[0, 1]))
                tree, _ = compose(f, doc, doc["point"], depth=1)
                self.assertEqual(verify(tree)["price"], str(Fraction(1, 2**z)))
        t = projection("any", "minones", window((1, 1), (1, 2)))
        self.assertEqual(verify(certificate(bundle([t]), {"k": 2}))["status"], "incomplete")
        self.assertRaises(ValueError, certificate, contacts(), {"k": 2})

    def test_joint_pin_and_price_search(self):
        from vcsp.tune import tune

        cfg = read(ROOT / "experiments/vcsp/pivots.json")
        scalar, base = tune(cfg, maximum=0)
        fitted, report = tune(cfg)
        self.assertEqual(base["tried"], 1)
        self.assertEqual(report["tried"], 9)
        self.assertEqual(verify(scalar)["rules"]["cover"]["price"], "63/64")
        self.assertEqual(verify(fitted)["rules"]["cover"]["price"], "81/128")
        for doc, name in [(scalar, 1), (fitted, 2)]:
            selected = doc["library"]["entries"][-1]
            self.assertEqual([a["pin"] for a in selected["rule"]["actions"]], [[name], [-name]])
        f = load_instance("weighted", ROOT / "tests/fixtures/vcsp/pivots.wcnf")
        tree, info = compose(f, fitted, fitted["point"], depth=1)
        self.assertEqual(verify(tree)["price"], "81/128")
        self.assertEqual(info["explored"], 96)
        self.assertEqual(apply_tree(tree, lambda x: x.optimum())[0], f.optimum()[0])
        b = deepcopy(fitted)
        b["library"]["entries"][-1]["rule"]["actions"].pop()
        self.assertRaises(ValueError, verify, b)

    def test_two_independent_counter_prices(self):
        from vcsp.tune import tune

        rows = [["or", [1, 2], None], ["or", [1, 3], None], ["and", [1, 4], None], ["and", [1, 5], None]]
        p = template("signed", rows, [])
        cfg = dict(pattern=p, grammar=dict(literals=[1, -1], max_pins=1, add=[], outside=[]), q="4/3", mark=1)
        single, _ = tune(cfg, maximum=1)
        joint, _ = tune(cfg)
        best = lambda doc: Fraction(verify(doc)["rules"]["cover"]["price"])
        self.assertLess(best(joint), best(single))
        self.assertEqual(len(joint["point"]), 3)
        f = convert(
            "signed", [([1, 2], 1), ([1, 3], 1), ([-1, -4], -2), ([-1, -5], -3), ([1], 7), ([1, -3], 3)]
        )
        check_instance(self, joint, f, dict(roles=[1, 2, 3, 4, 5], positions=[0, 1, 2, 3]))


if __name__ == "__main__":
    unittest.main()
