"""Replayed v3 paths and offline views, including unresolved candidates."""
from fractions import Fraction
import unittest

from search.synthesize import certificate
from synthesis.language import normalize
from test_synthesis import config, synthesize
from visualize import explore, page
from visualizer.priority import identifier, table
from visualizer.v3 import price


class SynthesisExplorer(unittest.TestCase):
    def test_refined_priority_map(self):
        self.assertEqual(identifier("r", {"binary": 0, "ternaries": 1}), "r/count=0/ternary=1")
        self.assertEqual(identifier("r", {"rare_width": 2}), "r/rare=2")
        # Two distinct exact sums that round to 1.0 in the browser.
        n = 10**25
        bases = {k: [n-1, n] for k in "ABCUVDE"}
        bases["q"] = [2, 1]
        control = [dict(kind="header", policy={"nodes": []}),
                   dict(kind="branch", id="x", family="five-32", drops=[1, 1],
                        decision="d", regimes=[], observations={}),
                   dict(kind="branch", id="excluded")]
        scenarios = [dict(part=part, powers=[[-1, 0, 0, 0, 0, 0, 0, e]]*2, price=[n-e, n])
                     for e, part in [(1, "cheaper"), (0, "worst")]]
        short = dict(bases=bases, induction={}, branches=[
            dict(id="x", effects=[], scenarios=scenarios),
            dict(id="excluded", exclusion={"capacity": [2, 1]})])
        view = table(control, short)
        first, other = view["branches"]
        self.assertEqual(first["cost"], other["cost"])
        self.assertEqual(first["id"], "x/worst")
        self.assertEqual(other["powers"][1][-1], 1)
        self.assertGreater(other["slack"], 0)
        self.assertIn("excluded", view["exclusions"])
        scenarios[0]["price"] = [1, 1]
        with self.assertRaisesRegex(ValueError, "terms"):
            table(control, short)

    def test_local_proofs_follow_outcomes_not_json_order(self):
        cfg = normalize(config("weighted-31"))
        tree = synthesize(cfg)[0].node
        tree["children"].reverse()
        model = explore(certificate(cfg, tree).decode())
        self.assertEqual(model["view"], "synthesis")
        self.assertEqual((model["q"], model["q_exact"]), ("1.3803", True))
        leaves = model["report"]["leaves"]
        rows = model["rows"]
        self.assertEqual(len(rows), 67)
        costs = [Fraction(leaves[r["leaf"]]["cost"]) for r in rows]
        self.assertEqual(costs, sorted(costs, reverse=True))
        for r in rows:
            leaf = leaves[r["leaf"]]
            outcome = leaf["path"][-1][-1]
            edge = next(e for e in tree["children"] if e["choice"] == outcome)
            self.assertEqual(r["proof"], edge["child"]["proof"])
        tree["children"][0]["child"]["drops"][0] += 1
        with self.assertRaisesRegex(ValueError, "frontier"):
            explore(certificate(cfg, tree).decode())

    def test_partial_and_expensive_results(self):
        cfg = normalize(config("weighted-31"))
        cfg["limits"]["inspections"] = 0
        tree = synthesize(cfg)[0].node
        model = explore(certificate(cfg, tree).decode())
        self.assertEqual(model["report"]["status"], "incomplete")
        self.assertEqual(len(model["rows"]), 1)
        self.assertEqual(model["rows"][0]["issue"], 0)
        self.assertIsNotNone(model["rows"][0]["leaf"])
        message = "</script><script>1</script>"
        node = dict(kind="open", reason="state-limit", details=dict(comment=message))
        model = explore(certificate(cfg, node).decode())
        self.assertIsNone(model["rows"][0]["leaf"])
        self.assertEqual(model["rows"][0]["issue"], 0)
        self.assertNotIn(message, page(model))

    def test_other_domains_and_rounding(self):
        for name in ("finite-small", "minones-coupled"):
            cfg = normalize(config(name))
            tree = synthesize(cfg)[0].node
            model = explore(certificate(cfg, tree).decode())
            self.assertEqual(model["report"]["profile"], cfg["profile"])
            self.assertTrue(all(r["proof"] for r in model["rows"]))
        below = Fraction(1) - Fraction(1, 10**25)
        self.assertEqual(float(below), 1.0)
        self.assertIn("−", price(below))
        self.assertIn("+", price(2-below))


if __name__ == "__main__":
    unittest.main()
