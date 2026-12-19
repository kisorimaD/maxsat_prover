"""Language boundaries, independently replayed checkpoints and extra actions."""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from search.synthesize import certificate, hide, provenance, run, score
from search.synthesis.contacts import hypotheses
from search.synthesis.failures import frontier
from search.synthesis.finite_local import group_frontier
from synthesis.finite import applicable
from synthesis.language import CONTACT, normalize, read_json
from synthesis.priority import alternatives, scenario, cost
from synthesis.weighted import Solver, dispatch, read_wcnf
from verifier.v3 import verify
from verifier.v3.priority import contacts, transitions, program
from test_synthesis import config, finite_instances, oracle, synthesize


class Controls(unittest.TestCase):
    def test_weighted_census(self):
        from synthesis_weights import census, differential
        from verifier.v3.finite import instances

        # Include runs of every possible length, three colours, and
        # widths at which not even one normalized formula exists.
        for width, weights in ((1, [7]), (2, [1, 2]), (3, [1, 7, 11])):
            data = config("finite-small")
            data["domain"].update(width=width, weights=weights, clauses=list(range(1, 7)))
            cfg = normalize(data)
            for raw in (False, True):
                stats = {}
                inputs = sum(n for *_, n in instances(cfg, raw, stats))
                self.assertEqual(stats, census(cfg["domain"]))
                self.assertEqual(inputs, sum(v["kept"] for v in stats.values()))

        cfg = normalize(config("finite-small"))
        plan, report, _ = synthesize(cfg)
        stats = differential(2, 4, (1, 2), {"small": Solver(cfg, plan.node)})
        self.assertEqual(stats["kept"], report["normalization"]["2/4"]["kept"])
        self.assertEqual((stats["repeated"], stats["identical"]), (530, 368))
        self.assertEqual(stats["penalties"], {0: 578, 1: 387, 2: 93})

    def test_best_witness_for_equal_upper_prices(self):
        from verifier.v3.finite_bound import full_information

        cfg = normalize(config("finite-weights-local"))
        q = F(cfg["target"])
        terms = [q**-i for i in range(6)]
        easy = ((1, 2), (1, 2), (-2,), (-1, -2))
        hard = ((-1, -2, -3), (-1, 3), (2, -3), (2, 3), (1, -2))
        first = full_information(easy, cfg, terms)
        bound = full_information(hard, cfg, terms, first)
        self.assertEqual(F(first["price"]), terms[4])
        self.assertEqual(F(bound["price"]), terms[2]+terms[3])
        self.assertEqual(sorted(p["drop"] for p in bound["products"]), [2, 3])
        self.assertTrue(all(p["required"] == p["slots"] == 5 for p in bound["pairs"]))
        self.assertEqual(full_information(easy, cfg, terms, bound), bound)

    def test_exhaustive_resume_is_bound_to_solver_and_proofs(self):
        import synthesis_exhaustive as run

        tasks = list(run.batches(2, 4))
        key = run.experiment(tasks, {"proof": "first"})
        run.initialize({})
        label, seen, hist = run.evaluate(tasks[0])
        self.assertEqual((label, seen, sum(hist.values())), ("2/4", 70, 33))
        finished = {"0": [seen, *(hist[r] for r in range(5))]}
        with TemporaryDirectory() as work:
            path = Path(work)/"progress.json"
            run.checkpoint(path, key, finished, 2.5)
            self.assertEqual(run.restore(path, key, tasks), (finished, 2.5))
            other = run.experiment(tasks, {"proof": "second"})
            with self.assertRaisesRegex(ValueError, "changed experiment"):
                run.restore(path, other, tasks)
            path.write_text(path.read_text().replace("2500", "9999"))
            with self.assertRaisesRegex(ValueError, "damaged"):
                run.restore(path, key, tasks)
            finished["0"][0] -= 1
            run.checkpoint(path, key, finished, 2.5)
            with self.assertRaisesRegex(ValueError, "inconsistent batch"):
                run.restore(path, key, tasks)

    def test_published_experiments_round_trip(self):
        examples = Path(__file__).resolve().parents[1]/"experiments"
        for path in sorted(examples.glob("*.json")):
            with self.subTest(path=path.name):
                cfg = normalize(read_json(path.read_bytes()))
                self.assertEqual(normalize(read_json(json.dumps(cfg))), cfg)

    def test_incumbent_uses_the_declared_tie_break(self):
        for kind in ("template", "symbolic", "finite"):
            smaller = dict(domain=dict(kind=kind), maximum="1/2", nodes=12, inspections=2)
            fewer = dict(smaller, nodes=16, inspections=1)
            self.assertEqual(score(fewer) < score(smaller), kind != "finite")
            self.assertLess(score(dict(fewer, maximum="1/3")), score(smaller))

    def test_components_and_rank(self):
        data = config("weighted-components")
        data.update(target="2", predicates=[], actions=["assign-both"], inspect=[])
        cfg = normalize(data)
        plan, report, _ = synthesize(cfg)
        self.assertEqual(report["status"], "verified")
        self.assertEqual(plan.node["bound"], "1/4")
        self.assertEqual(report["leaves"][0]["action"], "components")
        trace = []
        rows = [((v,), w) for w in (3, 5) for v in (1, -8, 24)] + [((-v,), 7) for v in (1, -8, 24)]
        result = Solver(cfg, plan.node, trace).solve(rows)
        self.assertEqual((result["reward"], result["true"]), (oracle(rows), [1, 24]))
        self.assertEqual(next(r["sizes"] for r in trace if r["event"] == "components"), [3, 3, 3])
        self.assertEqual(frontier(cfg, plan.node, rows)[0], [6, 6, 6])
        for broken in (dict(plan.node, minimum=4), dict(plan.node, bound="1/8"), plan.node["next"]):
            with self.assertRaises(ValueError):
                verify(certificate(cfg, broken).splitlines())
        with self.assertRaisesRegex(ValueError, "component certificate"):
            normalize(dict(data, target="6/5"))
        with self.assertRaisesRegex(ValueError, "components must"):
            normalize(dict(data, domain=dict(kind="symbolic", components=1)))
        previous = normalize(dict(data, domain=dict(kind="symbolic")))
        with self.assertRaises(ValueError):
            verify(certificate(previous, plan.node).splitlines())
        fixed = hide(cfg, deepcopy(plan.node), ["/next/next"])
        replacement, partial, _ = synthesize(fixed)
        self.assertEqual(replacement.node, plan.node)
        self.assertEqual(partial["manual_fraction"], "1/3")

    def test_strict_language_and_domain_binding(self):
        for text in ('{"x":0,"x":1}', '{"target":1.375}', '{"target":Infinity}'):
            with self.assertRaises(ValueError):
                read_json(text)
        for key, wrong in (("seed", True), ("inspect", ["look-ahead"]), ("select", ["oracle"]),
                           ("lemmas", ["unlisted"]), ("target", "1/1"), ("mode", "replay")):
            with self.assertRaises(ValueError):
                normalize(dict(config("weighted-31"), **{key: wrong}))
        cfg = normalize(config("weighted-31"))
        plan, _, _ = synthesize(cfg)
        original = certificate(cfg, plan.node).splitlines()
        verify(original, expected=cfg)
        with self.assertRaisesRegex(ValueError, "different experiment"):
            verify(original, expected=dict(cfg, target="3/2"))
        with self.assertRaisesRegex(ValueError, "after root"):
            verify(original+[b"{}"])
        for key in ("language", "registry"):
            first = read_json(original[0])
            first[key] = "0"*64
            with self.assertRaisesRegex(ValueError, "unsupported language"):
                verify([json.dumps(first), *original[1:]])

    def test_split_thresholds_are_one_search_family(self):
        data = config("weighted-root")
        original = normalize(data)
        data["predicates"] = [dict(p, values=[v]) for p in reversed(data["predicates"]) for v in p["values"]]
        data["predicates"].append(data["predicates"][0])
        merged = normalize(data)
        self.assertEqual(merged, original)
        self.assertTrue(all(r["source"] == "synthesized" for r in provenance(merged)["thresholds"]))

    def test_timeout_import_and_stale_incumbent(self):
        cfg = normalize(config("weighted-31"))
        with TemporaryDirectory() as work:
            out = Path(work)
            first = run(cfg, out)
            data = (out/"proof.jsonl").read_bytes()
            interrupted = run(cfg, out, seconds=0)
            self.assertEqual(interrupted["optimization"], "interrupted")
            self.assertEqual(interrupted["incumbent_sha256"], first["candidate_sha256"])
            self.assertEqual((out/"proof.jsonl").read_bytes(), data)
            self.assertEqual(read_json((out/"open.jsonl").read_text())["reason"], "timeout")
            self.assertEqual(run(cfg, out, memory_mib=1)["optimization"], "interrupted")
            self.assertEqual(read_json((out/"open.jsonl").read_text())["reason"], "memory-limit")
            self.assertEqual((out/"proof.jsonl").read_bytes(), data)
            self.assertEqual(run(cfg, out, resume=True)["status"], "verified")
            tree = read_json((out/"tree.json").read_text())
            receipt = run(cfg, out/"manual", imported=tree)
            self.assertEqual(receipt["origin"], "derived")
            self.assertEqual(receipt["manual_fraction"], "1")
            self.assertEqual(receipt["synthesis"]["states"], 0)
            self.assertTrue(all(x["source"] == "derived" for x in receipt["leaves"]))
            manual_cfg = read_json((out/"manual/config.json").read_text())
            tree["clause"] = 1
            with self.assertRaisesRegex(ValueError, "changed imported"):
                verify(certificate(manual_cfg, tree).splitlines())
            (out/"proof.jsonl").write_text("stale-format\n")
            self.assertIn("previous_error", run(cfg, out))
            self.assertEqual((out/"proof.jsonl").read_bytes(), data)

    def test_resume_below_one_exposure(self):
        cfg = normalize(config("weighted-31"))
        with TemporaryDirectory() as work:
            out = Path(work)
            states = 0
            for attempt in range(10):
                result = run(cfg, out, resume=attempt > 0, states=32)
                self.assertEqual(result["synthesis"]["resumed"], states)
                visited = result["synthesis"]["states"]
                self.assertLessEqual(visited, states+32)
                self.assertGreater(visited, states)
                states = visited
                if attempt < 2:
                    self.assertEqual(result["status"], "incomplete")
                    queue = read_json((out/"queue.json").read_text())
                    self.assertTrue(any(job["kind"] == "exposure" and job["state"]["required"] == 67
                                        for job in queue["pending"]))
                    self.assertFalse((out/"proof.jsonl").exists())
                if result["status"] == "verified":
                    break
            self.assertEqual(result["status"], "verified")
            self.assertEqual((out/"proof.jsonl").read_bytes(), certificate(cfg, synthesize(cfg)[0].node))

    def test_wcnf(self):
        valid = "c example\np wcnf 2 3\n2 -1\n2 0 7 0\n9 1 1 0\n"
        self.assertEqual(read_wcnf(valid), (((-1, 2), 2), ((), 7), ((1, 1), 9)))
        for text in ("p wcnf 2 0\n1 1 0", "p cnf 2 1\n1 2 0", "p wcnf 1 1\n1 2 0",
                     "p wcnf 1 1 4\n1 1 0", "2 -1", "0 1 0", "-1 -2 0"):
            with self.assertRaises(ValueError):
                read_wcnf(text)

    def test_trace_stream_commit_and_interruption(self):
        from synthesis.io import writer
        from synthesis.solve import Trace, solve

        data = config("weighted-components")
        data.update(target="2", predicates=[], actions=["assign-both"], inspect=[])
        cfg = normalize(data)
        plan = synthesize(cfg)[0]
        with TemporaryDirectory() as work:
            proof, wcnf, log = [Path(work)/name for name in ("proof", "input", "trace")]
            proof.write_bytes(certificate(cfg, plan.node))
            wcnf.write_text("p wcnf 2 6\n4 1 0\n1 1 0\n6 -1 0\n9 -2 0\n1 -2 0\n4 2 0\n")
            trace = []
            answer = solve(proof, wcnf, trace)
            self.assertEqual(answer["penalty"], 9)
            with writer(log) as stream:
                again = solve(proof, wcnf, stream)
            self.assertEqual(again["true"], answer["true"])
            self.assertEqual(list(map(read_json, log.read_bytes().splitlines())), trace)
            previous = log.read_bytes()
            with self.assertRaises(ValueError), writer(log) as stream:
                print('{"rule":"split"}', file=Trace(stream))
                raise ValueError("aborted")
            self.assertEqual(log.read_bytes(), previous)
            self.assertEqual(set(Path(work).iterdir()), {proof, wcnf, log})

    def test_expensive_candidate_has_a_reproducible_input(self):
        data = config("weighted-31")
        data["limits"]["inspections"] = 0
        cfg = normalize(data)
        with TemporaryDirectory() as work:
            out = Path(work)
            report = run(cfg, out)
            sample = (out/"violation.wcnf").read_bytes()
            trace = read_json((out/"violation-trace.json").read_text())
            self.assertEqual(sha256(sample).hexdigest(), trace["wcnf_sha256"])
            self.assertEqual(report["candidate_sha256"], trace["candidate_sha256"])
            tree = read_json((out/"candidate.jsonl").read_text().splitlines()[1])["tree"]
            rows = read_wcnf(sample.decode())
            drops, path = frontier(cfg, tree, rows)
            self.assertEqual((drops, path), (trace["drops"], trace["path"]))
            self.assertEqual(drops, [3, 1])
            self.assertEqual(sum(F(cfg["target"])**-d for d in drops), F(trace["cost"]))
            self.assertGreater(F(trace["cost"]), 1)
            self.assertEqual(run(cfg, out, states=0)["optimization"], "interrupted")
            self.assertFalse((out/"violation.wcnf").exists())
            self.assertFalse((out/"violation-trace.json").exists())

    def test_tiny_bound_and_hole(self):
        data = config("weighted-root")
        data.update(target="2", terminals=["tiny"], lemmas=[], predicates=[
            dict(scope="formula", field="m", op="<=", values=[6])])
        data["fixed"] = dict(kind="test", test=["formula", "m", "<=", 6],
                             yes=dict(kind="terminal", name="tiny", bound=6), no=dict(kind="hole"))
        plan, report, _ = synthesize(data)
        self.assertFalse(report["full_synthesis"])
        rows = [((1, 2, 3, 4), 1), ((-1, -2, -3, -4), 9), ((1, -2, 3, -4), 5)]
        trace = []
        self.assertEqual(Solver(normalize(data), plan.node, trace).solve(rows)["reward"], oracle(rows))
        self.assertTrue(any(x.get("name") == "tiny" for x in trace))
        data.pop("fixed")
        cfg = normalize(data)
        partial = hide(cfg, deepcopy(plan.node), ["/no/next"])
        replacement, receipt, _ = synthesize(partial)
        self.assertEqual(replacement.node, plan.node)
        self.assertEqual(receipt["manual_fraction"], "3/4")
        bad = deepcopy(plan.node)
        bad["yes"], bad["no"] = bad["no"], bad["yes"]
        with self.assertRaisesRegex(ValueError, "tiny"):
            verify(certificate(cfg, bad).splitlines())
        with self.assertRaisesRegex(ValueError, "hole"):
            hide(cfg, plan.node, ["/no/yes"])

    def test_symbolic_witnesses_are_distinct(self):
        data = config("weighted-root")
        predicates = [
            dict(scope=scope, field=field, op=">=", values=[v])
            for scope, field, v in (("exists-variable", "positive", 3), ("exists-variable", "negative", 3),
                                    ("selected", "negative", 3))]
        data.update(predicates=predicates, target="2", actions=["assign-both"], inspect=[])
        yes, no = dict(kind="hole"), dict(kind="hole")
        data["fixed"] = dict(kind="test", test=["exists-variable", "positive", ">=", 3], witness="w0",
            no=no, yes=dict(kind="test", test=["exists-variable", "negative", ">=", 3], witness="w1",
                no=no, yes=dict(kind="select", by="first", source="w0", next=dict(kind="test",
                    test=["selected", "negative", ">=", 3], binding="w0", yes=yes, no=no))))
        plan, report, _ = synthesize(data)
        self.assertEqual(report["status"], "verified")
        rows = [((1, -2), 2), ((1,), 4), ((1, 2), 1), ((-1, -2), 3), ((-2,), 7)]
        path = []
        _, selected = dispatch(plan.node, rows, lambda e, **kw: path.append(kw.get("result")))
        self.assertEqual((selected, path[:4]), (1, [True, True, None, False]))
        data.pop("fixed")
        cfg = normalize(data)
        disputed = deepcopy(plan.node)
        disputed["yes"]["yes"]["next"]["binding"] = "w1"
        with self.assertRaisesRegex(ValueError, "substituted"):
            verify(certificate(cfg, disputed).splitlines())

    def test_maximum_is_local_to_its_source(self):
        # A maximum among the balanced witnesses says nothing about high
        # singleton degrees outside that set.
        data = config("weighted-root")
        data.update(target="2", actions=["assign-both"], inspect=[], predicates=[
            dict(scope="exists-variable", field="minority", op=">=", values=[2]),
            dict(scope="selected", field="degree", op="<", values=[5])])
        hole = dict(kind="hole")
        data["fixed"] = dict(kind="test", test=["exists-variable", "minority", ">=", 2], witness="w0",
            no=hole, yes=dict(kind="select", by="max-degree", source="w0", next=dict(kind="test",
                        test=["selected", "degree", "<", 5], binding="w0", yes=hole, no=hole)))
        _, report, _ = synthesize(data)
        first = report["dispatch"][0]
        self.assertIn((report["degree_ray"], 1), first["global_degrees"])
        self.assertEqual(first["selected_degrees"], [(2, 2)])
        self.assertNotIn((3, 2), first["global_degrees"])

    def test_exact_centre_without_bounded_neighbours(self):
        data = config("weighted-root")
        atom = ["exists-variable", "degree", "=", 3]
        data.update(target="2", actions=["group-cover"], predicates=[
            dict(scope=atom[0], field=atom[1], op=atom[2], values=[atom[3]])],
            fixed=dict(kind="test", test=atom, witness="w0", no=dict(kind="hole"),
                       yes=dict(kind="select", by="first", source="w0", next=dict(kind="local-hole"))))
        data["limits"]["tests"] = 1
        plan, report, _ = synthesize(data)
        proof = plan.node["yes"]["next"]
        self.assertEqual((proof["kind"], proof["neighbours"]), ("local", []))
        self.assertEqual(report["open"], 1)
        self.assertEqual(report["leaves"][0]["action"], "cover")
        proof["neighbours"] = [[2, 1], [1, 2]]
        with self.assertRaisesRegex(ValueError, "neighbour classes"):
            verify(certificate(normalize(data), plan.node).splitlines())

    def test_unreachable_manual_action_is_not_silently_removed(self):
        data = config("weighted-root")
        data.update(target="2", predicates=[
            dict(scope="exists-variable", field="degree", op="<", values=[2])],
            fixed=dict(kind="test", test=["exists-variable", "degree", "<", 2], witness="w0",
                       yes=dict(kind="select", by="first", source="w0", next=dict(kind="hole")),
                       no=dict(kind="hole")))
        with self.assertRaisesRegex(ValueError, "unreachable fixed yes branch"):
            synthesize(data)
        data["fixed"]["yes"] = dict(kind="hole")
        plan, report, _ = synthesize(data)
        self.assertEqual(plan.node["yes"], dict(kind="impossible"))
        self.assertEqual(report["status"], "verified")


class FiniteControls(unittest.TestCase):
    def test_correct_but_nonminimum_fold_is_outside_the_bench_language(self):
        from verifier.v3.finite import price_of

        # Exactly one of the four clauses is false on each valuation.
        # Two complementary selectors also realize the optimum, but one
        # empty head already represents every singleton support.
        rows = ((1, 2), (-1, 2), (1, -2), (-1, -2))
        cfg = normalize(config("finite-small"))
        q = F(cfg["target"])
        action = dict(kind="pair-fold", groups=[dict(ids=[1, 2, 3, 4], head=[])])
        self.assertEqual(price_of(action, rows, [1, 2], None, cfg, q), q**-4)
        action["groups"] = [dict(ids=[1, 2], head=[5]), dict(ids=[3, 4], head=[-5])]
        with self.assertRaisesRegex(ValueError, "nonminimum finite fold"):
            price_of(action, rows, [1, 2], None, cfg, q)

    def test_complete_two_bit_product_oracle(self):
        # With two variables an exposure sees the full signed matrix. Every
        # proper product is a singleton or an unordered pair of bit strings.
        # Any inclusion-minimal cover needs at most four products.
        data = config("ablation")
        data.update(select=["first"], predicates=[], inspect=["expose-neighbour"], actions=["group-cover"])
        q = F(data["target"])
        inputs = []
        for rows in finite_instances(2, (4, 5, 6)):
            def index(c):
                return sum((1 if l > 0 else 2)*3**(abs(l)-1) for l in c)
            clauses = sorted((c for c, _ in rows), key=index)
            x = 1 if sum((1 in c)-(-1 in c) for c in clauses) >= 0 else -1
            incident = [c for c in clauses if x in c or -x in c]
            direct = sum(q**-sum(l in c or c == (-l,) for c in clauses) for l in (x, -x))
            inputs.append((clauses, x, incident, direct))

        def all_covers(pattern):
            scores = [{j for j, c in enumerate(pattern) if a in c or b in c}
                      for a in (-1, 1) for b in (-2, 2)]
            actions = []
            for cardinality in (1, 2):
                for rows in combinations(scores, cardinality):
                    # A clause disappears if its truth value is fixed.
                    drop = len(pattern)-len(set.union(*rows)-set.intersection(*rows))
                    if drop:
                        covers = {i for i, old in enumerate(scores) if any(old <= kept for kept in rows)}
                        actions.append((covers, q**-drop))
            return [(sum(x[1] for x in family), size+1)
                    for size in range(1, 5) for family in combinations(actions, size)
                    if len(set.union(*(x[0] for x in family))) == 4]

        candidates = [(max(r[3] for r in inputs), 4)]
        for site in range(min(len(r[2]) for r in inputs)):
            possibilities, empty = {}, []
            for clauses, x, incident, direct in inputs:
                if len(incident[site]) == 1:
                    empty.append(direct)
                    continue
                y = incident[site][1]
                pattern = tuple(tuple(a*x if abs(a) == 1 else a*y//2 for a in c) for c in clauses)
                if pattern not in possibilities:
                    possibilities[pattern] = all_covers(pattern)
            if empty:
                possibilities[()] = [(max(empty), 3)]
            threshold = max(min(options)[0] for options in possibilities.values())
            total = 2+sum(min(size for cost, size in options if cost <= threshold)
                          for options in possibilities.values())
            candidates.append((threshold, total))
        plan, report, _ = synthesize(data)
        self.assertEqual((plan.price, plan.size), min(candidates))
        self.assertEqual(plan.size, report["nodes"])
        self.assertLess(plan.price, candidates[0][0])
        bounds = report["bench_lower_bound"]
        self.assertTrue(bounds["price_and_size_optimal"])
        self.assertEqual(bounds["minimum_nodes_at_bound"], plan.size)
        self.assertEqual([(F(row["price"]), row["minimum_nodes"]) for row in bounds["alternatives"]],
                         candidates)

    def test_frozen_program_preserves_order_and_costs_no_states(self):
        data = config("finite-small")
        plan, _, _ = synthesize(data)
        locked = deepcopy(plan.node["tree"])
        self.assertEqual(locked["next"]["kind"], "observe")
        locked["next"]["children"].reverse()
        data.update(fixed=locked, target="2", mode="reach")
        data["limits"]["states"] = 1
        actual, report, budget = synthesize(data)
        self.assertEqual(actual.node["tree"], locked)
        self.assertEqual(report["manual_fraction"], "1")
        self.assertEqual(budget.stats["states"], 0)
        with TemporaryDirectory() as work:
            checked = run(normalize(data), Path(work), states=0)
            self.assertEqual(checked["status"], "verified")
            self.assertEqual(checked["manual_fraction"], "1")
        # A legal pair of singleton groups in a different order than
        # generated by the search remains usable as a frozen sibling.
        data["fixed"] = dict(kind="test", test=["exists-variable", "degree", ">=", 4], witness="w0",
            yes=dict(kind="select", by="first", source="all", next=dict(
                kind="products", op="group-cover", groups=[[1], [0]], binding="all")),
            no=dict(kind="hole"))
        actual, report, budget = synthesize(data)
        self.assertEqual(actual.node["tree"]["yes"], data["fixed"]["yes"])
        self.assertEqual(report["status"], "verified")
        self.assertEqual(budget.stats["states"], 1)

    def test_violation_survives_quotient(self):
        data = config("ablation")
        data.update(actions=["assign-both"], inspect=[], predicates=[], select=["first"])
        _, report, _ = synthesize(data)
        self.assertEqual(report["status"], "incomplete")
        sample = report["violation"]
        rows = [(tuple(c), w) for c, w in sample["input"]]
        self.assertTrue(applicable(rows, normalize(data)["domain"]))
        self.assertTrue(any(sorted(rows) == sorted(candidate)
                            for candidate in finite_instances(2, (4, 5, 6))))
        price = sum(F(data["target"])**-sum(x in c or c == (-x,) for c, _ in rows) for x in (1, -1))
        self.assertGreater(price, 1)
        self.assertEqual(price, F(sample["cost"]))

    def test_incidence_limit_does_not_claim_optimality(self):
        cfg = normalize(config("finite-small"))
        with TemporaryDirectory() as work:
            folder = Path(work)
            first = run(cfg, folder, incidences=2)
            self.assertEqual(first["optimization"], "interrupted")
            queue = read_json((folder/"queue.json").read_text())
            self.assertEqual(queue["pending"][0]["state"]["required"], 87)
            result = run(cfg, folder, resume=True, incidences=87)
            self.assertEqual(result["optimization"], "optimal-on-declared-bench")
            self.assertLess(F(result["maximum"]), F(first["maximum"]))
            trials = list(map(read_json, (folder/"history.jsonl").read_bytes().splitlines()))
            root = next(r for r in trials if r["kind"] == "finite" and not r["path"])
            self.assertEqual(root["frontier"][0]["cost"], result["maximum"])
            self.assertEqual(root["compared"], len(root["alternatives"]))
            self.assertTrue(any("test" in a for a in root["alternatives"]))
            sites = {a["site"] for r in trials if r["kind"] == "finite-local"
                     for a in r["alternatives"] if a.get("op") == "expose-neighbour"}
            self.assertTrue({0, 1, 2} <= sites)

    def test_shared_scenarios(self):
        # The two complementary rows attain their maximum on different
        # formulas. Summing separate maxima would produce the wrong answer.
        point = group_frontier(1, [((1, False), (2, False))]*2, {
            1: (F(1, 2), F(1, 4)), 2: (F(1, 4), F(1, 2))})
        self.assertEqual(len(point), 1)
        self.assertEqual(point[0][0], (F(3, 4), F(3, 4)))

    def test_scoped_signed_class(self):
        data = config("finite-small")
        data["domain"].update(signature=[[2, 1], [3, 1]], clauses=[4])
        data["predicates"] = [dict(scope="exists-variable", field=name, op=">=", values=[2])
                              for name in ("positive", "negative", "binary-contacts")]
        cfg = normalize(data)
        plan, r, _ = synthesize(cfg)
        sources = [f for f in finite_instances(2, [4], (1, 2), True) if applicable(f, cfg["domain"])]
        self.assertEqual(r["inputs"], len(sources))
        self.assertTrue(sources)
        solver = Solver(cfg, plan.node)
        for f in sources:
            self.assertEqual(solver.solve(f)["reward"], oracle(f))
        data["domain"]["signature"] = [[2, 1], [3, 2]]
        with self.assertRaises(ValueError):
            normalize(data)


class PriorityControls(unittest.TestCase):
    def test_tangent_requires_all_seven_slopes(self):
        from verifier.v3.short import supporting_interval

        # A tiny envelope with two equalities 1/(qD)+1/(qD) <= 1
        # and D/q+D/q <= 1. At D=1 the derivatives in D cancel.
        point = (F(2), *(F(1) for _ in range(6)))
        powers = {"a": [[-1, 0, 0, 0, 0, 0, -1]]*2, "b": [[-1, 0, 0, 0, 0, 0, 1]]*2}
        node = dict(kind="short-tangent", lower=[3, 2], weights=dict(a=[3, 8], b=[3, 8]))
        result = supporting_interval(node, point, powers)
        self.assertEqual(result["gap"], "1/4")
        with self.assertRaisesRegex(ValueError, "invalid short tangent"):
            supporting_interval(dict(node, weights=dict(a=[3, 4])), point, powers)
        with self.assertRaisesRegex(ValueError, "nonpositive"):
            supporting_interval(dict(node, weights=dict(a=[-1, 4], b=[1, 1])), point, powers)
        with self.assertRaisesRegex(ValueError, "wrong short support"):
            supporting_interval(dict(node, weights=dict(extra=[1, 4])), point, powers)

    def test_short_measure(self):
        from priority.solve import BASES, mass, measure_features
        from synthesis.language import digest, language

        data = config("priority-short")
        self.assertNotEqual(digest(language(normalize(data))),
                            digest(language(normalize(config("priority-free")))))
        data["domain"]["policy"] = "compatibility"
        with self.assertRaises(ValueError):
            normalize(data)
        point = (*BASES, F(999, 1000))
        rows = (((1, 2, 3), 9), ((-1, 2), 4), ((-3,), 2), ((2, -3, 5, 6), 1))
        self.assertEqual(measure_features(rows, point)[-1], 2)
        raw = alternatives(rows, dict(op="assign-both", by="first", index=0))
        effects = scenario(rows, raw, point)
        self.assertEqual(cost(point, effects), sum(mass(f, point) for _, f in raw)/mass(rows, point))
        with self.assertRaises(ValueError):
            cost(BASES, effects)
        with self.assertRaises(ValueError):
            measure_features(rows, point[:-2])

    def test_incidence_contract(self):
        from synthesis.language import digest, language

        data = config("priority-incidence")
        self.assertNotEqual(digest(language(normalize(data))),
                            digest(language(normalize(config("priority-short")))))
        data["measure"] = config("priority-free")["measure"]
        with self.assertRaisesRegex(ValueError, "requires the short measure"):
            normalize(data)

    def test_joint_incidence_enumerations(self):
        from search.synthesis.short import variants, extend, label
        from verifier.v2.weighted_dispatch import premises
        from verifier.v3.incidence import partition

        def replay(family, drops, effects, exclusion=None, **obs):
            decision = "mixed-singleton" if drops == [6, 1] else "active"
            row = dict(id=family, family=family, drops=drops, decision="decision/"+decision, observations=obs,
                       effects=[dict(facts=premises(family, *drops, obs, side)) for side in range(2)])
            case = dict(effects=[dict(powers=v) for v in effects], exclusion=exclusion)
            expected = []
            for v in variants(row, True):
                powers = [list(extend(row, p, s, v)) for s, p in enumerate(effects)]
                expected.append((label(family, v), dict(v, powers=powers)))
            self.assertEqual(partition(row, case), expected)
            return [d for _, d in expected]

        counts = []
        for flag in (0, 1):
            for lost in (1, 2):
                p = [[-6, 0, -3, 0, lost-2, 0], [-1, 0, -1, 0, flag, 0]]
                trials = replay("singleton-branch", [6, 1], p, binary=flag, triples=lost)
                counts.append(len(trials))
                if flag:
                    self.assertEqual(trials[-1]["powers"][1][4], lost)
                else:
                    self.assertEqual(trials[0]["survivors"], 3+lost)
                    self.assertEqual(trials[-1]["powers"][0], p[0]+[-3])
        self.assertEqual(counts, [4, 4, 3, 5])
        p = [[-4, -3, 0, 0, 0, 0], [-3, -3, 0, 0, 0, 0]]
        binary, ternary = replay("cubic-branch", [4, 3], p)
        self.assertEqual(binary["powers"][0], [-4, -3, 0, 0, 1, 0, -4])
        self.assertEqual(ternary["powers"], [p[0]+[-3], p[1]+[-2]])
        exclusion = dict(capacity=[2, 1], demands=[[1, 1, 2, 2], [1, 2, 1, 3], [2, 1, 3, 1], [2, 2, 2, 2]])
        self.assertEqual(replay("cubic-unit", [4, 3], p, exclusion), [])
        exclusion["demands"].pop()
        with self.assertRaisesRegex(ValueError, "wrong cubic-unit exclusion"):
            replay("cubic-unit", [4, 3], p, exclusion)

    def test_short_width_cases(self):
        from search.synthesis.short import shifts
        from verifier.v2.weighted_dispatch import premises
        from verifier.v3.short import width_cases

        def cases(family, drops, **obs):
            facts = premises(family, *drops, obs, False)
            row = dict(family=family, drops=drops, observations=obs, effects=[dict(facts=facts)])
            choices = list(width_cases(row))
            self.assertEqual(choices, [(t, *removed, extra) for t, removed, extra in shifts(row)])
            if drops == [5, 1]:
                facts["moves"] += 1
                with self.assertRaisesRegex(ValueError, "surviving neighbour"):
                    list(width_cases(row))
            return choices

        for k in range(5):
            self.assertEqual(len(cases("five-singleton", [5, 1], binary=k)), 5-k)
        for k in (0, 1):
            self.assertEqual(len(cases("singleton-branch", [5, 1], binary=k)), 4-k)
        self.assertEqual(cases("regular-22", [2, 2], binary=[1, 2]), [(None, 1, 0, 0)])
        self.assertEqual(cases("singleton-branch", [6, 1], binary=0, triples=1), [(None, 3, 0, 0)])
        self.assertEqual(cases("singleton-branch", [6, 1], binary=1, triples=2), [(None, 0, 0, 0)])

    def test_trial_catalogue_rejects_missing_or_changed_programs(self):
        from priority.solve import BASES, read_wcnf as read_fixture
        from search.synthesis.core import Budget
        from search.synthesis.joint import Actions, Recorder, stream
        from verifier.v3.trials import audit

        data = config("priority-free")
        data.update(select=["first"], actions=["assign-both", "unit-dominance"], inspect=[])
        data["limits"].update(centres=1, inspections=0, branch_depth=0)
        cfg = normalize(data)
        source = read_fixture(Path(__file__).parent/"fixtures/priority/five-0.wcnf")
        with TemporaryDirectory() as work, Recorder() as solver:
            budget = Budget(cfg)
            budget.out = out = Path(work)
            _, rows = solver.clean(source)
            initial = solver.last
            rule, children = solver.step(rows)
            corpus = {"test": (rows, dict(effects=scenario(rows, children), support=[rule]))}
            actions = Actions(budget, solver, corpus)
            best = actions.comparisons(BASES, {"kind": "fallback"})["test"]["alternatives"]
            example = dict(source=source, cleanup=initial, alternatives={
                           category: solver.witness(rows, p["program"]) for category, p in best.items()})
            bases = {k: [v.numerator, v.denominator] for k, v in zip("qABCUV", BASES)}
            tree = dict(examples={"test": example}, control=[dict(bases=bases)])
            result = audit(tree, cfg, out)
            self.assertEqual(result["programs"], 3)
            path = out/"effects.jsonl"
            original = list(map(read_json, path.read_bytes().splitlines()))
            path.write_bytes(stream(original[:-1]))
            with self.assertRaisesRegex(ValueError, "missing 1 programs"):
                audit(tree, cfg, out)
            path.write_bytes(stream(original+original[:1]))
            with self.assertRaisesRegex(ValueError, "duplicate"):
                audit(tree, cfg, out)
            for active in (True, False):
                trials = deepcopy(original)
                item = next(row["effects"] for row in trials if bool(row["effects"]["test"]) == active)
                if active:
                    item["test"][0][1] += 1
                else:
                    item["test"] = [[-1, 0, 0, 0, 0, 0]]
                path.write_bytes(stream(trials))
                with self.assertRaisesRegex(ValueError, "incorrect trial effects|inapplicable trial"):
                    audit(tree, cfg, out)
            path.write_bytes(stream(original))
            traces = out/"trial-cleanups.jsonl"
            records = list(map(read_json, traces.read_bytes().splitlines()))
            records[0]["cleanup"]["penalty"] += 1
            traces.write_bytes(stream(records))
            with self.assertRaises(ValueError):
                audit(tree, cfg, out)

    def test_order_implications(self):
        trials = list(hypotheses())
        self.assertEqual(len(trials), 2)
        policy = read_json((Path(__file__).resolve().parents[1]/"profiles/weighted_priority.json").read_text())
        self.assertEqual(sum(r["closed"] for r in trials), 1)
        for row in trials:
            evidence = dict(row, control=[dict(policy=policy)])
            if row["closed"]:
                self.assertIn("union<=4", contacts(evidence))
                evidence["implications"].pop()
                with self.assertRaisesRegex(ValueError, "witnesses"):
                    contacts(evidence)
            else:
                with self.assertRaisesRegex(ValueError, "contact implication"):
                    contacts(evidence)
        data = config("priority-free")
        data["lemmas"].remove(CONTACT)
        with TemporaryDirectory() as work:
            r = run(normalize(data), Path(work))
            self.assertEqual(r["obligations"][0]["reason"], "missing-lemma")

    def test_table_and_weighted_unit(self):
        rows = (((1, 2), 7), ((1, 3), 9), ((-1,), 21), ((-2, -3), 4))
        cfg = normalize(config("priority-free"))
        for action in (dict(op="table", boundary=2), dict(op="unit-dominance", sign=-1),
                       dict(op="group-cover", site=0, other=0, groups=[[0], [1], [2], [3]])):
            node = dict(action, by="first", index=0)
            program(node, cfg, 1, 1)
            raw = alternatives(rows, node)
            verified = [(p, tuple(f)) for p, f in transitions(rows, node)]
            self.assertEqual(verified, raw)
            self.assertEqual(sum(w for _, w in rows)-oracle(rows),
                             min(p+sum(w for _, w in f)-oracle(f) for p, f in raw))
            point = tuple(map(F, ("1.4", ".93", ".98", ".986", ".983", ".994")))
            self.assertGreater(cost(point, scenario(rows, raw)), 0)
        for op in (dict(op="unit-dominance", sign=1), dict(op="table", boundary=1)):
            node = dict(op, by="first", index=0)
            self.assertIsNone(alternatives(rows, node))
            with self.assertRaises(ValueError):
                list(transitions(rows, node))
