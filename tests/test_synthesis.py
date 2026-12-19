"""Synthesis regressions. None of the search helpers read the interactive example."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest

from search.synthesize import Budget, certificate, run, search
from search.synthesis.core import Plan, combine, frontier, observation
from synthesis.language import ROOT, MINONES, normalize, read_json
from synthesis.weighted import Solver
from verifier.v3 import verify


def config(name):
    return read_json((ROOT/"experiments"/(name+".json")).read_text())


def synthesize(data):
    cfg = normalize(data)
    budget = Budget(cfg)
    plan = search(budget)
    stream = certificate(cfg, plan.node)
    report = verify(stream.splitlines(), cfg["profile"])
    assert report["maximum"] == plan.summary()["cost"]
    return plan, report, budget


def nodes(tree):
    if isinstance(tree, list):
        for item in tree:
            yield from nodes(item)
    elif isinstance(tree, dict):
        if "kind" in tree:
            yield tree
        for item in tree.values():
            yield from nodes(item)


def oracle(rows):
    vs = sorted({abs(x) for c, _ in rows for x in c})
    return max(sum(w for c, w in rows if not set(a).isdisjoint(c)) for a in product(*[(v, -v) for v in vs]))


class Local(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cfg = normalize(config("weighted-31"))
        cls.plan, cls.report, _ = synthesize(cls.cfg)

    def test_blind_neighbourhood(self):
        plan = self.plan
        self.assertEqual(self.report["status"], "verified")
        self.assertEqual(self.report["scope"], "family")
        self.assertEqual(plan.node["op"], "expose-neighbour")
        self.assertEqual(len(plan.node["children"]), 67)
        self.assertEqual(plan.observations, 1)
        self.assertLess(plan.price, 1)
        self.assertEqual(self.report["open"], 0)
        data = config("weighted-31")
        data["domain"]["order"] = [-1, 1, 1, 1]
        permuted = synthesize(data)[0]
        self.assertEqual(permuted.node["clause"], 1)
        self.assertEqual(plan.price, permuted.price)
        data["limits"]["inspections"] = 0
        direct, report, _ = synthesize(data)
        self.assertEqual(direct.node["drops"], [3, 1])
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual(report["obligations"][0]["reason"], "expensive")
        data["limits"].update(inspections=1, variables=1)
        self.assertEqual(synthesize(data)[0].price, direct.price)

    def test_untrusted_local(self):
        def reject(edit, reason):
            tree = deepcopy(self.plan.node)
            edit(tree)
            # Re-sign the corrupted stream to exercise semantics, not just SHA.
            with self.assertRaisesRegex(ValueError, reason):
                verify(certificate(self.cfg, tree).splitlines())
        reject(lambda t: t["children"].pop(), "missing")
        reject(lambda t: t.update(fresh=1), "identification")
        reject(lambda t: t["children"][1]["choice"]["placements"].__setitem__(3, 0), "placement")
        def edge(t):
            return next(n for n in nodes(t) if n["kind"] == "cover")["alternatives"][0]
        reject(lambda t: edge(t).update(mask=0), "mask")
        reject(lambda t: edge(t).update(images=[1, 1]), "substitution")
        reject(lambda t: edge(t).update(offset={"integer": "999"}), "offset")
        reject(lambda t: edge(t).update(decrease=-1), "drop")
        reject(lambda t: next(n for n in nodes(t) if n["kind"] == "strategy").update(drops=[]), "frontier")
        reject(lambda t: t.update(op="probe"), "forbidden")

    def test_wide_weights_and_execution(self):
        # The second variable is exposed negatively in one input and
        # positively in the other. Its other occurrences include an alias
        # in a known clause and an external singleton.
        for y in (2, -2):
            f = [((1, -y), 7), ((1,), 2**560), ((1, y), 13), ((-1, y), 5), ((-y,), 3)]
            trace = []
            result = Solver(self.cfg, self.plan.node, trace).solve(f)
            self.assertEqual(result["reward"], oracle(f))
            self.assertEqual(next(e["variable"] for e in trace if e["event"] == "centre"), 1)
            step = next(e for e in trace if e["event"] == "inspect")
            self.assertEqual((step["clause"], step["site"], step["literal"]), (3, 4, y))

    def test_budget_resume(self):
        data = config("weighted-31")
        data["limits"]["states"] = 120
        cfg = normalize(data)
        with TemporaryDirectory() as work:
            out = Path(work)
            first = run(cfg, out)
            self.assertGreater(first["synthesis"]["queued"], 0)
            self.assertTrue((out/"queue.json").exists())
            second = run(cfg, out, resume=True)
            self.assertEqual(second["status"], "verified")
            self.assertGreater(second["synthesis"]["resumed"], 0)
            saved = (out/"proof.jsonl").read_bytes()
            data["limits"]["states"] = 0
            interrupted = run(normalize(data), out)
            self.assertEqual(interrupted["status"], "incomplete")
            self.assertEqual((out/"proof.jsonl").read_bytes(), saved)
            with self.assertRaisesRegex(ValueError, "different experiment"):
                run(cfg, out, resume=True)


def finite_instances(n, sizes, weights=(1,), repeats=False):
    """Slow, explicit reference including all weight choices."""
    words = [tuple(x*(i+1) for i, x in enumerate(pattern) if x)
             for pattern in product((-1, 0, 1), repeat=n) if any(pattern) and pattern.count(0) >= n-3]
    for size in sizes:
        if repeats:
            instances = combinations_with_replacement(product(words, weights), size)
        else:
            instances = (tuple(zip(clauses, prices)) for clauses in combinations(words, size)
                         for prices in product(weights, repeat=size))
        for rows in instances:
            counts = Counter(l for c, _ in rows for l in c)
            if all(counts[v] and counts[-v] and counts[v]+counts[-v] >= 3 for v in range(1, n+1)):
                yield rows


def enumerate_trees(instances, thresholds, depth, q):
    """Direct tree enumeration for existential tests and m. No DP or pruning."""
    def degree(f, v):
        return sum(v in c or -v in c for c, _ in f)

    def eligible(f, v, condition):
        if type(condition) is int:
            return degree(f, v) >= condition
        sides = [[c for c, _ in f if x in c] for x in (v, -v)]
        if condition == "minority":
            return min(map(len, sides)) >= 2
        if condition == "rare-length":
            return any(len(side) == 1 and len(side[0]) >= 2 for side in sides)
        raise AssertionError(condition)

    def choices(group, available, left, inherited=None):
        if not group:
            yield F(0), 1
            return
        selectors = list(product(available, ("first", "max-degree")))
        for required, by in selectors:
            costs = []
            for f in group:
                candidates = [v for v in (1, 2) if eligible(f, v, required)]
                x = candidates[0] if by == "first" else max(candidates, key=lambda v: degree(f, v))
                costs.append(sum(q**-sum(lit in c or c == (-lit,) for c, _ in f) for lit in (x, -x)))
            yield max(costs), 3+int(inherited != (required, by))
        if left:
            for d in [None, *thresholds]:
                def answer(f):
                    if d is None:
                        return len(f) >= 5
                    return any(eligible(f, x, d) for x in (1, 2))
                a = [f for f in group if answer(f)]
                b = [f for f in group if not answer(f)]
                for chosen in [inherited, *[x for x in selectors if x != inherited]]:
                    for (p, s), (t, u) in product(choices(a, available+([d] if d else []), left-1, chosen),
                                                  choices(b, available, left-1, chosen)):
                        yield max(p, t), s+u+1+int(chosen != inherited)
    return min(choices(instances, [0], depth))


class FiniteBench(unittest.TestCase):
    def test_two_tests_strictly_improve_stopping(self):
        data = config("ablation")
        data.update(actions=["assign-both"], inspect=[])
        data["predicates"][0] = dict(scope="formula", field="m", op=">=", values=[5])
        formulas = list(finite_instances(2, (4, 5, 6)))
        prices = []
        for depth in (0, 1, 2):
            data["limits"]["tests"] = depth
            plan, _, _ = synthesize(data)
            prices.append(plan.price)
            optimum = enumerate_trees(formulas, ["minority", "rare-length"], depth, F(data["target"]))
            self.assertEqual((plan.price, plan.size), optimum)
        self.assertEqual(prices[0], prices[1])
        self.assertLess(prices[2], prices[1])
        # A shared max-degree selection serves both outer leaves.
        self.assertEqual(plan.size, 13)
        self.assertEqual(plan.node["tree"]["kind"], "select")

    def test_exhaustive_tree_oracle(self):
        data = config("finite-3")
        data["domain"]["variables"] = [2]
        data["predicates"].pop(1)
        examples = list(finite_instances(2, range(1, 7)))
        for values in ([4], [4, 5]):
            for depth in (0, 1, 2):
                data["limits"]["tests"] = depth
                data["predicates"][0]["values"] = values
                plan, report, budget = synthesize(data)
                self.assertEqual((plan.price, plan.size), enumerate_trees(examples, values, depth, F("13/8")))
                self.assertEqual(report["inputs"], len(examples))
                bound = report["bench_lower_bound"]
                self.assertEqual(F(bound["price"]), plan.price)
                self.assertTrue(bound["price_and_size_optimal"])
                self.assertIn(sorted((tuple(c), w) for c, w in bound["input"]), map(sorted, examples))
                self.assertEqual(len(bound["centres"]), 2)
                self.assertEqual(min(F(c["cost"]) for c in bound["centres"]), F(168, 169))
                self.assertEqual(budget.optimization, "optimal-on-declared-bench")
                if depth == 2:
                    self.assertGreater(budget.hits, 0)
        data["predicates"].reverse()
        self.assertEqual(synthesize(data)[0], plan)
        data["actions"] = []
        _, empty, resources = synthesize(data)
        self.assertEqual(empty["status"], "incomplete")
        self.assertIn("row", empty["obligations"][0]["details"])
        self.assertIn("neighbour", empty["obligations"][0]["next"])
        self.assertEqual(resources.optimization, "exhausted-no-admissible-action")
        data["actions"] = ["tiny"]
        with self.assertRaises(ValueError):
            normalize(data)

    def test_aggregate_cost_size_tradeoff(self):
        # The right child's cost masks the expensive but much smaller left.
        left = frontier([Plan(F(1, 3), 9, {}), Plan(F(1, 2), 1, {})])
        right = [Plan(F(2, 3), 1, {})]
        candidates = combine([left, right], lambda c: observation({}, c))
        self.assertEqual([(p.price, p.size) for p in candidates], [(F(2, 3), 3)])

    def test_weights_repeats_and_recovery(self):
        cfg = normalize(config("finite-small"))
        plan, report, _ = synthesize(cfg)
        self.assertEqual(report["status"], "verified")
        self.assertGreater(report["inspections"], 0)
        # A visible neighbour rules out the one-bit lower certificate.
        # The independent relaxation with all bits free is valid but loose.
        bound = report["bench_lower_bound"]
        self.assertEqual(bound["scope"], "full information on one input")
        self.assertLess(F(bound["price"]), plan.price)
        self.assertFalse(bound["tight"])
        self.assertNotIn("centres", bound)
        solver = Solver(cfg, plan.node)
        count = 0
        for rows in finite_instances(2, (3, 4), (1, 2), True):
            self.assertEqual(solver.solve(rows)["reward"], oracle(rows))
            count += 1
        self.assertEqual(count, report["inputs"])
        tree = deepcopy(plan.node)
        next(n for n in nodes(tree) if n["kind"] == "observe")["children"].pop()
        with self.assertRaisesRegex(ValueError, "missing finite observation"):
            verify(certificate(cfg, tree).splitlines())

    def test_two_strategies_import_and_witness(self):
        data = config("finite-3")
        data["domain"] = dict(kind="finite", variables=[2], clauses=[4, 5])
        hole = {"kind": "hole"}
        data["fixed"] = {
            "kind": "test", "test": ["exists-variable", "degree", ">=", 4], "witness": "w0",
            "yes": {"kind": "select", "source": "w0", "by": "first", "next": {
                "kind": "test", "test": ["selected", "minority", ">=", 2], "binding": "w0",
                "yes": hole, "no": hole}},
            "no": hole}
        a, report, _ = synthesize(data)
        self.assertEqual((report["origin"], report["status"]), ("derived", "verified"))
        data["fixed"]["yes"]["by"] = "max-degree"
        b = synthesize(data)[0]
        self.assertNotEqual(a.node, b.node)
        data.pop("fixed")
        cfg = normalize(data)
        for plan in (a, b):
            self.assertEqual(verify(certificate(cfg, plan.node).splitlines())["status"], "verified")
        for change in ("witness", "branch", "reorder", "counts"):
            t = deepcopy(a.node)
            root = t["tree"]
            if change == "witness":
                root["yes"]["next"]["binding"] = "all"
            if change == "branch":
                root.pop("no")
            if change == "reorder":
                t["tree"] = root["yes"]
            if change == "counts":
                t["normalization"]["2/4"]["kept"] += 1
            with self.assertRaises((ValueError, KeyError)):
                verify(certificate(cfg, t).splitlines())


class Symbolic(unittest.TestCase):
    def test_negative_facts_and_lemma(self):
        # Three-variable type (2,1) units are the only possible final class.
        data = config("weighted-root-matching")
        data.update(target="2", inspect=[], actions=["assign-both"])
        def direct():
            return dict(kind="select", source="all", by="first", next=dict(kind="hole"))
        data["fixed"] = dict(kind="test", test=["exists-variable", "degree", ">=", 5],
                witness="w0", yes=direct(), no=dict(kind="test",
                test=["exists-variable", "majority", ">=", 3], witness="w1",
                yes=direct(), no=dict(kind="test", test=["exists-variable", "minority", ">=", 2],
                witness="w2", yes=direct(), no=dict(kind="test",
                test=["exists-variable", "rare-length", ">=", 2], witness="w3",
                yes=direct(), no=dict(kind="terminal", name="matching", lemma="matching-v1")))))
        plan, report, _ = synthesize(data)
        self.assertEqual(report["status"], "conditional")
        data.pop("fixed")
        cfg = normalize(data)
        for mutation in ("lemma", "absence", "drop"):
            t = deepcopy(plan.node)
            if mutation == "lemma":
                t["no"]["no"]["no"]["no"]["lemma"] = "unlisted"
            if mutation == "absence":
                t["no"]["no"]["no"] = t["no"]["no"]["no"]["no"]
            if mutation == "drop":
                t["yes"]["next"]["drops"][0] += 1
            with self.assertRaises(ValueError):
                verify(certificate(cfg, t).splitlines())
        rows = [((1, 2), 19), ((1, -3), 1), ((2, -3), 17), ((-1,), 7), ((-2,), 11), ((3,), 2)]
        trace = []
        self.assertEqual(Solver(cfg, plan.node, trace).solve(rows)["reward"], oracle(rows))
        self.assertTrue(any(r.get("name") == "matching" for r in trace))

    def test_arbitrary_weights_and_normalization(self):
        data = config("weighted-root")
        data.update(target="2", predicates=[], actions=["assign-both"])
        data["limits"]["tests"] = 0
        plan, report, _ = synthesize(data)
        self.assertTrue(report["full_synthesis"])
        solver = Solver(normalize(data), plan.node)
        rng = Random(31)
        for _ in range(80):
            rows = [(tuple(rng.randint(1, 6)*rng.choice([-1, 1]) for _ in range(rng.randrange(8))),
                     rng.randrange(1, 2**123)) for _ in range(rng.randrange(14))]
            self.assertEqual(solver.solve(rows)["reward"], oracle(rows))


class Coupled(unittest.TestCase):
    def test_rule_aliases_and_budget(self):
        data = config("minones-coupled")
        plan, report, budget = synthesize(data)
        self.assertEqual(plan.price, F(12914210503, 13125517024))
        self.assertEqual((len(plan.node["actions"]), report["status"]), (5, "verified"))
        self.assertGreater(len(budget.history), 1)
        broken = json.loads(json.dumps(plan.node))
        broken["actions"][0][0] = [2, 7]
        with self.assertRaisesRegex(ValueError, "alias"):
            verify(certificate(normalize(data), broken).splitlines(), MINONES)
        data["limits"]["pins"] = 2
        self.assertEqual(synthesize(data)[1]["status"], "incomplete")
        data["target"] = "6/5"
        _, unsupported, _ = synthesize(data)
        self.assertEqual(unsupported["status"], "incomplete")
        self.assertEqual(unsupported["obligations"][0]["details"]["requires"], "q * mu > 1")
