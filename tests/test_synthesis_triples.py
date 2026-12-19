"""Independent checks for the optional degree-three induction and reductions."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from search.synthesize import Budget, certificate, run
from search.synthesis.failures import frontier
from search.synthesis.local import LocalSearch, Worker, head
from synthesis.language import digest, language, normalize
from synthesis.triples import count, double, inject, tight
from synthesis.weighted import Solver, clean
from verifier.v3 import Report, verify
from verifier.v3.finite_bound import full_information
from verifier.v3.local import initial, replay
from test_synthesis import config, oracle, synthesize


class Triples(TestCase):
    @classmethod
    def setUpClass(cls):
        data = config("weighted-triples")
        data.update(target="2", domain=dict(kind="symbolic", discount="9/10"),
                    predicates=[], actions=["assign-both"], inspect=[])
        cls.cfg = normalize(data)
        cls.plan, cls.report, _ = synthesize(cls.cfg)

    def test_domain_and_ray(self):
        old = normalize(config("weighted-root"))
        self.assertNotEqual(digest(language(old)), digest(language(self.cfg)))
        self.assertEqual(self.report["status"], "verified")
        self.assertEqual(self.report["ray_ratio"], "5/9")
        self.assertEqual(self.plan.price, (F(5, 9)+F(5, 9)**2)/F(9, 10))
        for discount in ("1/2", "0", "1", "3/2", "1/0", True):
            with self.assertRaises(ValueError):
                normalize(dict(self.cfg, domain=dict(kind="symbolic", discount=discount)))
        with self.assertRaises(ValueError):
            normalize(dict(old, domain=self.cfg["domain"]))
        with self.assertRaises(ValueError):
            normalize(dict(self.cfg, domain=dict(kind="symbolic", components=True)))
        with self.assertRaises(ValueError):
            verify(certificate(self.cfg, self.plan.node).splitlines(), expected=old)
        cheaper = normalize(dict(self.cfg, target="7/4"))
        report = verify(certificate(cheaper, self.plan.node).splitlines())
        self.assertEqual(report["status"], "incomplete")
        self.assertTrue(report["obligations"][0]["details"]["expensive_positive_negative_rare"])

    def test_injection_or_closed_set(self):
        # Exhaust every multiset of up to five triples on five positions.
        # Independently decide existence by all subsets of the left side.
        neighbourhoods = list(combinations(range(5), 3))
        checked = 0
        for n in range(1, 6):
            for choices in combinations_with_replacement(neighbourhoods, n):
                graph = dict(enumerate(choices))
                ok, match = inject(graph)
                feasible = all(len(set().union(*subset)) >= nvars for nvars in range(1, n+1)
                               for subset in combinations(choices, nvars))
                self.assertEqual(ok, feasible)
                self.assertEqual(len(set(match.values())), len(match))
                self.assertTrue(all(i in graph[v] for i, v in match.items()))
                if ok:
                    self.assertEqual(set(match.values()), set(graph))
                    closed = tight(graph, match)
                    strict = all(len(set().union(*subset)) > nvars for nvars in range(1, n+1)
                                 for subset in combinations(choices, nvars))
                    self.assertEqual(not closed, strict)
                    self.assertTrue(all(set(graph[v]) <= closed.keys() for v in closed.values()))
                    if strict:
                        two = all(len(set().union(*subset)) >= nvars+2 for nvars in range(1, n+1)
                                  for subset in combinations(choices, nvars))
                        for shifts in product(range(3), repeat=n):
                            signed = {i: sites[s:]+sites[:s] for i, (sites, s) in enumerate(zip(choices, shifts))}
                            block = double(signed)
                            self.assertEqual(block is None, two)
                            if block:
                                x, owners = block
                                self.assertNotIn(x, owners.values())
                                self.assertEqual(len(set(owners.values())), len(owners))
                                self.assertTrue(all(i in graph[v] for i, v in owners.items()))
                                union = set(owners).union(signed[x][:2])
                                self.assertEqual(len(union), len(owners)+2)
                                self.assertTrue(all(set(graph[v]) <= union for v in [x, *owners.values()]))
                else:
                    self.assertTrue(match)
                    self.assertTrue(all(set(graph[v]) <= match.keys() for v in match.values()))
                checked += 1
        self.assertEqual(checked, 3002)

    def test_refit_requires_a_verified_compatible_source(self):
        with TemporaryDirectory() as work:
            source = Path(work)/"proof.jsonl"
            out = Path(work)/"next"
            data = certificate(self.cfg, self.plan.node)
            source.write_bytes(data)
            with self.assertRaisesRegex(ValueError, "new directory"):
                run(self.cfg, source.parent, refit_from=source)
            with self.assertRaisesRegex(ValueError, "unfrozen"):
                run(self.cfg, out, refit_from=source, imported=self.plan.node)
            with self.assertRaisesRegex(ValueError, "unfrozen"):
                run(normalize(config("weighted-root")), out, refit_from=source)
            with self.assertRaisesRegex(ValueError, "verified root"):
                run(dict(self.cfg, seed=121), out, refit_from=source)
            with self.assertRaisesRegex(ValueError, "rising and falling"):
                run(self.cfg, out, refit_from=source)
            self.assertEqual(source.read_bytes(), data)
            incomplete = dict(self.cfg, target="7/4")
            source.write_bytes(certificate(incomplete, self.plan.node))
            with self.assertRaisesRegex(ValueError, "verified root"):
                run(incomplete, out, refit_from=source)
            self.assertFalse(out.exists())

    def test_guard_and_autarky(self):
        guard = (((1, 2), 4), ((1, -2), 3), ((1, 2), 1), ((-1,), 5))
        block = (((5, 6, 7, 8), 1), ((-5, -6, 7, 8), 1 << 180), ((-5, -6, -7, -8), 13))
        tight_block = tuple((c[:-1], w) for c, w in block)
        trace = []
        solver = Solver(self.cfg, self.plan.node, trace)
        for rows in (guard, block, tight_block, guard+block):
            trace.clear()
            answer = solver.solve(rows)
            self.assertEqual(answer["reward"], oracle(rows))
            events = [e["event"] for e in trace]
            self.assertEqual("guard" in events, rows not in (block, tight_block))
            self.assertEqual("autarky" in events, rows != guard)
            if rows in (block, tight_block):
                self.assertEqual(next(e["tight"] for e in trace if e["event"] == "autarky"), rows == tight_block)
            _, rest, _ = clean(rows, degree_three=True)
            self.assertEqual(clean(rest, degree_three=True), (0, rest, []))
            self.assertEqual((len(rest), count(rest)), (0, 0) if rows in (block, tight_block) else (4, 2))
            self.assertEqual(clean(rows)[1], tuple((tuple(sorted(c)), w) for c, w in rows))
        self.assertIsNone(frontier(self.cfg, self.plan.node, guard))
        pair = tuple(((a, b), w) for a, b, w in [(1, 2, 1), (-1, 2, 3), (1, -2, 9)])
        trace.clear()
        self.assertEqual(solver.solve(pair)["reward"], 13)
        self.assertTrue(any(e.get("majority") for e in trace))

    def test_joint_cost_depends_on_negative_tests(self):
        cfg = normalize(config("weighted-triples"))
        q, a = F(cfg["target"]), F(cfg["domain"]["discount"])
        order = [1, 1, 1, -1]
        state = head(order, "unit")
        degrees = ((1, 2), (2, 1), (2, 2), (3, 1), (1, 3))
        with Worker() as worker:
            engine = LocalSearch(Budget(cfg), worker)
            plan = engine.materialize(engine.options(state, degrees, 0)[0])
            self.assertEqual(plan.price, q**-4*a**3 + q**-1)
            self.assertLessEqual(plan.price, 1)
            self.assertEqual(engine.fixed_price(plan.node, plan.size, degrees).price, plan.price)
        for cap in (degrees, degrees+((2, 3), (3, 2)), ()):
            report = Report(cfg)
            value = replay(plan.node, initial(order, "unit"), cap, 0, report, [])
            self.assertEqual(value <= 1, cap == degrees)
            self.assertEqual("joint" in report.leaves[0], bool(cap))
        # At exact drops each of three distinct neighbours becomes a triple.
        rows = [((1, x), x) for x in (2, 3, 4)]+[((-1,), 3)]
        rows += [((x,), 7) for v in (2, 3, 4) for x in (v, -v, -v)]
        self.assertEqual(count(rows), 0)
        tree = dict(kind="select", by="first", source="all", next=dict(
            kind="local", degree=[3, 1], proof=plan.node))
        drops, path = frontier(cfg, tree, rows)
        self.assertEqual(drops, [4, 1])
        self.assertEqual([x["change"] for x in path if x["event"] == "normalized-call"], [3, 0])

    def test_full_information_lower_bound(self):
        cfg = normalize(config("finite-3-opt"))
        terms = [F(cfg["target"])**-i for i in range(7)]
        rows = ((1,), (2,), (3,), (-1, -2), (-2, -3), (-3, -1))
        bound = full_information(rows, cfg, terms)
        self.assertEqual(F(bound["price"]), terms[3]+terms[4]+2*terms[6])
        self.assertEqual(len(bound["minimal_supports"]), 7)
        self.assertTrue(all(p["required"] == p["slots"] == 5 for p in bound["pairs"]))
