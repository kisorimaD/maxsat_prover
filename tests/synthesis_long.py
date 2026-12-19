"""End-to-end differential tests on fresh v3 artifacts. See check-synthesis-long."""
import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from minones.solve import Solver as MinOnes, read_cnf, satisfied
from search.witness import ring
from search.synthesize import certificate, run
from synthesis.io import save
from synthesis.language import WEIGHTED, digest, encode, read_json, require
from synthesis.priority import Solver as Priority, coefficients
from synthesis.weighted import Neighbourhood, Solver, clean, read_wcnf, score
from verifier.v3 import verify
from verifier.v3.priority import examples
from verifier.v3.short import replay as replay_short
from test_synthesis import finite_instances, oracle


def checked(folder):
    stream = (folder/"proof.jsonl").read_bytes().splitlines()
    cfg = read_json((folder/"config.json").read_text())
    result = verify(stream, WEIGHTED, expected=cfg)
    require(result["status"] in ("conditional", "verified"), "incomplete long experiment")
    return cfg, read_json(stream[1])["tree"], result


def rejected(function):
    try:
        function()
    except ValueError:
        return
    raise AssertionError("altered proof was accepted")


def random_inputs(seed, count):
    rng = Random(seed)
    for i in range(count):
        n = rng.randrange(1, 9)
        rows = []
        for _ in range(rng.randrange(1, 22)):
            row = rng.sample(range(1, n+1), rng.randrange(1, min(5, n)+1))
            if i % 7 == 1:
                row += row[:1]
            rows.append((tuple(v*rng.choice((-1, 1)) for v in row),
                         rng.randint(1, 10**(100 if i % 107 == 0 else 2))))
        yield tuple(rows)


def local_paths(cfg, tree, alternate, fitted=None):
    """Construct a concrete normalized input reaching each local outcome.

    Every unexposed tail of this result can be empty. Orient the first
    exposed literal as -101 so it sorts before either sign of the second
    neighbour in their shared clauses. The selected centre keeps the
    smallest absolute ID. This is just an instantiation for differential
    testing. Exhaustive placement coverage is checked by the v3 reader.
    """
    trace = []
    primary = Solver(cfg, tree, trace)
    checked = Counter()
    rng = Random(213122)
    if fitted:
        # The verifier independently enumerates signed placements. Its
        # order need not match the layout emitted by the search worker.
        leaves = {encode(x["path"]): x for x in fitted["leaves"] if "calls" in x}

    def visit(node, path, family, start=None):
        kind = node["kind"]
        if kind == "select":
            visit(node["next"], path+[["select", node["source"], node["by"]]], family)
        elif kind == "test":
            for name in ("yes", "no"):
                visit(node[name], path+[[node["test"], name]], family)
        elif kind == "local":
            visit(node["proof"], path, tuple(node["degree"]), node["proof"])
        elif kind == "inspect":
            for edge in node["children"]:
                visit(edge["child"], path+[[node["op"], node["clause"], edge["choice"]]], family, start)
        elif kind == "strategy":
            clauses = node["proof"]["formula"]["clauses"]
            require(all(t["kind"] == "any" for c in clauses for t in c["tails"]), "required tail in test")
            if fitted:
                leaf = leaves.pop(encode(path))
                require(leaf["drops"] == node["drops"], "frontier mismatch for the observed path")
                bound = Fraction(leaf["cost"])
            expected = [e[-1] for e in path if e[0] in ("empty-tail", "expose-neighbour")]
            for weighted in (False, True):
                names = {1: -7 if weighted and family[0] != family[1] else 7,
                         2: -101, 3: -53 if weighted or fitted else 53, 4: -23}
                rows = [(tuple(sorted(names[abs(l)]*(1 if l > 0 else -1) for l in c["literals"])),
                         rng.randrange(1, 1 << 180) if weighted else 1) for c in clauses]
                trace.clear()
                optimal = oracle(rows)
                require(primary.solve(rows)["reward"] == optimal, "local recovery mismatch")
                require(alternate.solve(rows)["reward"] == optimal, "alternate recovery mismatch")
                checked["weighted" if weighted else "unit"] += 1
                if fitted:
                    # The abstract case table includes a superset of the
                    # inputs left by the extra reductions. Test the actual
                    # action on every block, even a preempted one.
                    block = Neighbourhood(tuple(rows), names[1], [1]*family[0]+[-1]*family[1],
                                          lambda *args, **kw: None)
                    proof = block.inspect(start, primary.outcomes)
                    require(proof is node["proof"], "wrong concrete leaf")
                    gain, values = block.execute(proof, alternate.visit)
                    require(gain == optimal == score(rows, values), "raw block recovery")
                    if tuple(rows) != clean(rows, degree_three=True)[1]:
                        checked["preempted"] += 1
                        continue
                    require(trace[-1]["event"] == "mass" and Fraction(trace[-1]["price"]) <= bound,
                            "actual mass exceeded its leaf bound")
                    checked["normalized"] += 1
                choices = [e["choice"] for e in trace if e["event"] == "inspect"]
                centre = next(e["variable"] for e in trace if e["event"] == "select")
                rule = next(e["rule"] for e in trace if e["event"] == "action")
                require(centre == 7 and choices[:len(expected)] == expected and rule == node["proof"]["kind"],
                        f"missed local outcome in {family}")
            checked[str(family)] += 1
        else:
            require(kind == "assign-both", "unexpected root terminal")

    visit(tree, [], None)
    require(checked["unit"] == checked["weighted"] == (1397 if fitted else 543), "incomplete local coverage")
    if fitted:
        require(not leaves and checked["preempted"] and checked["normalized"],
                "incomplete triple coverage")
    return dict(checked)


def triple_checks(out, general):
    source, initial, baseline = checked(out/"blind/triples")
    cfg, tree, report = checked(out/"blind/triples-fit")
    require(report["full_synthesis"] and report["status"] == baseline["status"] == "verified"
            and not report["lemmas"] and not cfg["terminals"], "unexpected triple dependency")
    require(source["target"] == "6829/5000" and initial == tree and baseline["tree_sha256"] == digest(tree),
            "unexpected refitted tree")
    receipt = json.loads((out/"blind/triples-fit/report.json").read_text())
    fitted = receipt["provenance"]["refit"]
    require(fitted["source_tree"] == digest(initial) and fitted["source_config"] == digest(source)
            and fitted["discount"] == cfg["domain"]["discount"] and fitted["target"] == cfg["target"],
            "stale refit evidence")
    interval = report["triple_interval"]
    require(Fraction(interval["upper"]) == Fraction("1.365676519989626")
            and Fraction(interval["lower"]) == Fraction("1.365676519989625")
            and Fraction(interval["at_or_above"]["price"]) > 1
            and Fraction(interval["at_or_below"]["price"]) > 1, "wrong fixed-tree separation")
    for discount in ("24/25", "99/100"):
        changed = dict(cfg, domain=dict(cfg["domain"], discount=discount))
        invalid = verify(certificate(changed, tree).splitlines())
        require(invalid["status"] == "incomplete" and "triple_interval" not in invalid,
                "mismatched discount accepted")
    paths = local_paths(cfg, tree, general, report)
    # Each of three majority slots has a different degree-four neighbour.
    # With no extra drops this attains the upper joint price exactly.
    rows = [((1, v), v) for v in (2, 3, 4)]+[((-1,), 4)]
    rows += [((x,), 7) for v in (2, 3, 4) for x in (v, -v, -v)]
    trace = []
    answer = Solver(cfg, tree, trace).solve(rows)
    last = trace[-1]
    require(answer["reward"] == oracle(rows) and last["event"] == "mass" and
            last["children"] == [(9, 3), (12, 0)] and last["price"] == report["maximum"],
            "joint degree-four price is not attained")
    return Solver(cfg, tree), dict(status=report["status"], q=report["q"], fixed_lower=interval["lower"],
                                   discount=fitted["discount"], local_paths=paths, leaves=len(report["leaves"]))


def weighted(out, cfg, tree, priorities, seed, triples):
    trace = []
    solver = Solver(cfg, tree, trace)
    hits = Counter()
    results = {}
    for i, rows in enumerate(random_inputs(seed, 5000)):
        trace.clear()
        expected = oracle(rows)
        got = solver.solve(rows)
        require(got["reward"] == expected, f"weighted mismatch at {seed}/{i}")
        require(triples.solve(rows)["reward"] == expected, f"triple mismatch at {seed}/{i}")
        hits.update(e.get("rule", e.get("name", e["event"])) for e in trace)
        if i < 500:
            for priority in priorities:
                penalty, _ = priority.assignment(rows)
                require(penalty+expected == sum(w for _, w in rows), f"priority mismatch at {seed}/{i}")
    require(hits["fold"] and hits["cover"] and hits["inspect"], "missing local rule coverage")
    for name in ("five-0", "mixed-g5", "cubic-4-3"):
        rows = read_wcnf((ROOT/"tests/fixtures/priority"/(name+".wcnf")).read_text())
        expected = sum(w for _, w in rows)-oracle(rows)
        baseline = json.loads((out/"blind/root"/(name+".json")).read_text())
        require(baseline["penalty"] == expected == solver.solve(rows)["penalty"], "bad WCNF witness")
        fitted = json.loads((out/"blind/triples-fit"/(name+".json")).read_text())
        require(fitted["penalty"] == expected == triples.solve(rows)["penalty"], "bad fitted WCNF witness")
        for priority in priorities:
            require(priority.assignment(rows)[0] == expected, "priority fixture mismatch")
        results[name] = expected
    # Degree and width beyond the finite enumerations. Heavy repeated clauses
    # and sparse variable IDs exercise the concrete signed inverse maps.
    wide = tuple(range(2**40+100, 2**40+160))
    large = [(wide, 1 << 2048)]*60+[((-v,), v-2**40) for v in wide]
    result = solver.solve(large)
    require(result["penalty"] == 100 and result["true"] == [wide[0]], "monotone ray mismatch")
    fitted = triples.solve(large)
    require(fitted["penalty"] == 100 and fitted["true"] == [wide[0]], "triple ray mismatch")
    for priority in priorities:
        require(priority.assignment(large) == (100, [wide[0]]), "sparse priority recovery")
    return dict(seed=seed, oracle=5000, priority_oracle=500, actions=dict(hits), fixtures=results,
                wide_penalty=result["penalty"])


def ring_checks(priorities, general):
    """Eliminate each block by enumerating the four interface assignments.

    The only cross-block literal is 10 in (2,10). Use 12 for its copy
    in the next block. Exhaustive search within the conditioned block is
    small even when enumerating the whole 33-variable ring is impractical.
    """
    rows = read_wcnf((ROOT/"tests/fixtures/priority/five-0.wcnf").read_text())
    require(sum(c == (2, 10) for c, _ in rows) == 1 and
            all(abs(l) < 12 for c, _ in rows for l in c), "wrong ring interface")
    results = {}
    for weighted in (False, True):
        costs = {}
        block = [((2, 12) if c == (2, 10) else c, w if weighted else 1) for c, w in rows]
        for own, following in product((False, True), repeat=2):
            fixed = {10 if own else -10, 12 if following else -12}
            rest = [(tuple(l for l in c if -l not in fixed), w) for c, w in block if fixed.isdisjoint(c)]
            costs[own, following] = sum(w for _, w in rest)-oracle(rest)
        for n in (2, 3):
            expected = min(sum(costs[bits[j-1], bits[j]] for j in range(n))
                           for bits in product((False, True), repeat=n))
            formula = tuple(ring(n, weighted))
            for priority in priorities:
                penalty, chosen = priority.assignment(formula)
                actual = sum(w for c, w in formula if all((t > 0) != (abs(t) in chosen) for t in c))
                require(expected == penalty == actual, "ring witness mismatch")
            other = general.solve(formula)
            require(other["penalty"] == expected and other["cache_hits"] > 0, "component ring mismatch")
            results[f"{n}-{'weighted' if weighted else 'unit'}"] = expected
    return results


def finite(out, general, triples):
    cfg, tree, report = checked(out/"blind/bench")
    solver = Solver(cfg, tree)
    count = 0
    for rows in finite_instances(3, range(1, 7)):
        expected = oracle(rows)
        require(solver.solve(rows)["reward"] == expected, "three-variable differential")
        require(general.solve(rows)["reward"] == expected, "general strategy differential")
        require(triples.solve(rows)["reward"] == expected, "fitted strategy differential")
        count += 1
    require(count == report["inputs"] == 174384, "unexpected normalized three-variable count")
    result = json.loads((out/"finite-all/report.json").read_text())
    for experiment in (report, result):
        bound = experiment["bench_lower_bound"]
        require(bound["price_and_size_optimal"] and bound["price"] == "168/169", "no lower certificate")
    require(result["status"] == "verified" and result["inputs"] == 16268885 and
            result["maximum"] == "168/169" and result["optimization"] == "optimal-on-declared-bench",
            "wrong complete finite result")
    require(result["tree_sha256"] == result["incumbent"]["tree_sha256"], "stale finite result")
    return dict(oracle=count, root_oracle=count, triple_oracle=count, full=result["inputs"], maximum=result["maximum"])


def priority_resume(source):
    """Keep the original policy and all its audit files across a tied checkpoint."""
    manifest = read_json((source/"trial-manifest.json").read_bytes())
    cfg = read_json((source/"config.json").read_bytes())
    require(manifest["complete"], "missing complete trial catalogue")
    expected = {**manifest["files"], "proof.jsonl": manifest["candidate_sha256"]}
    with TemporaryDirectory() as work:
        folder = Path(work)
        for name in expected:
            shutil.copyfile(source/name, folder/name)
        # The first state fits the measure. No program can be admitted.
        # In compatibility mode the policy, price and size are unchanged.
        partial = run(cfg, folder, states=1)
        require(partial["status"] == "conditional" and partial["optimization"] == "interrupted" and
                partial["incumbent_sha256"] == manifest["candidate_sha256"] != partial["candidate_sha256"],
                "incomplete trial catalogue displaced the incumbent")
        require((folder/"candidate-trials/effects.jsonl").read_bytes() == b"" and
                not read_json((folder/"candidate-trials/trial-manifest.json").read_bytes())["complete"],
                "partial audit not separated")
        require(all(sha256((folder/name).read_bytes()).hexdigest() == checksum for name, checksum in expected.items()),
                "published audit changed during interruption")
        resumed = run(cfg, folder, resume=True)
        require(resumed["synthesis"]["resumed"] == 1 and resumed["optimization"] == "fixed-system" and
                resumed["candidate_sha256"] == manifest["candidate_sha256"] and
                read_json((folder/"trial-manifest.json").read_bytes()) == manifest,
                "resumed policy or trial files differ from uninterrupted run")
        return dict(queued=partial["synthesis"]["queued"], resumed=resumed["synthesis"]["resumed"],
                    artifacts=len(expected))


def priority_checks(out):
    cfg, free, report = checked(out/"priority-free")
    _, fixed, control = checked(out/"priority-compatibility")
    require(control["q"] == "5211/4000" and "dual" in control and "dual" not in report, "system scope")
    require(Fraction(control["fitted"]) == Fraction("1.302747233496478"), "wrong upper endpoint")
    require(Fraction(control["dual"]["lower"]) == Fraction("1.302747233496477"), "wrong lower endpoint")
    require(control["comparison"].keys() == report["comparison"].keys(), "different fixtures")
    trials = (out/"priority-free/effects.jsonl").read_bytes()
    require(trials == (out/"priority-compatibility/effects.jsonl").read_bytes(), "unequal trial catalogues")
    require((out/"priority-free/trial-cleanups.jsonl").read_bytes() ==
            (out/"priority-compatibility/trial-cleanups.jsonl").read_bytes(), "unequal trial witnesses")
    records = [read_json(line) for line in trials.splitlines()]
    effects = {encode(entry["program"]): entry["effects"] for entry in records}
    require(len(effects) == len(records) and effects, "missing or duplicate joint trials")
    for key, entry in report["comparison"].items():
        recorded = free["examples"][key]
        for action in [*recorded["alternatives"].values(), recorded["trial"]]:
            require(effects[encode(action["program"])][key] == action["effects"], "joint effects mismatch")
        require(Fraction(entry["chosen"]) <= Fraction(entry["baseline"]), "worse active example")
        if key.startswith("ring-"):
            require(len(entry["repeat"]["effects"]) == 4, "multiplicity of ring calls")
    # Recompute the digest each time. The old tangent must not be used as
    # a lower bound for a policy with different constraints.
    stale = dict(free, control=fixed["control"])
    rejected(lambda: verify(certificate(cfg, stale).splitlines()))
    point = coefficients(free["control"][0])
    for key in ("effects", "penalties", "continuations"):
        broken = deepcopy(free["examples"])
        broken["ring-2"]["repeat"][key].pop()
        rejected(lambda: examples(dict(free, examples=broken), point, cfg))
    broken = deepcopy(free["examples"])
    broken["five-0"]["trial"]["steps"][0]["offset"] += 1
    rejected(lambda: examples(dict(free, examples=broken), point, cfg))
    broken = deepcopy(free["examples"])
    broken["ring-2"]["repeat"]["continuations"][0]["branch"] = [[3], [-3]]
    rejected(lambda: examples(dict(free, examples=broken), point, cfg))
    counter = json.loads((out/"priority-free/priority-counterexample.json").read_text())
    require(counter["initial"]["path"] == counter["minimized"]["path"], "changed counterexample path")
    require(sum(Fraction(t["price"]) > 1 for t in counter["minimized"]["trials"]) == 1, "no violation")
    return free, dict(fitted=report["fitted"], fixed=control["dual"], active=report["active"],
                      programs=len(records), resume=priority_resume(out/"priority-compatibility"))


def attainment_checks(tree, report):
    """Verify that the tangent is forced even with the chosen extension."""
    from synthesis.priority import scenario
    from verifier.v3.attainment import replay

    evidence = tree["attainment"]
    point = coefficients(tree["short"])
    result = report["attainment"]
    require(len(evidence) == report["attained_constraints"] == 4 and
            sorted(evidence) == report["short_interval"]["support"] and
            result["lower"] == report["short_interval"]["lower"], "unattained tangent")
    sources = {encode(read_wcnf(p.read_text())) for p in (ROOT/"tests/fixtures/priority").glob("attain-*.wcnf")}
    require(sources == {encode(item["source"]) for item in evidence.values()}, "wrong concrete inputs")
    actual = {}
    with Priority(tree) as solver:
        for key, entry in evidence.items():
            rows = tuple((tuple(c), w) for c, w in entry["source"])
            paid, parent = solver.clean(rows)
            obs = {}
            name, children = solver.step(parent, observation=obs)
            require(not paid and parent == rows and not name.startswith("synthesized/") and
                    obs["assignments"] == entry["branch"], "not the actual support execution")
            changes = scenario(parent, children, point)
            require(encode(changes) == encode(result["instances"][key]["effects"]) and
                    [p for p, _ in children] == entry["penalties"], "different attained branch effects")
            actual[key] = changes
            require(solver.assignment(rows)[0] == len(rows)-oracle(rows), "wrong support optimum")

    def reject(mutate):
        broken = deepcopy(evidence)
        mutate(broken)
        rejected(lambda: replay(dict(tree, attainment=broken), point, actual))

    cubic = next(k for k in actual if k.startswith("cubic-branch/"))
    reject(lambda w: w.pop(cubic))
    reject(lambda w: w[cubic].update(trial=None))
    reject(lambda w: w[cubic]["trial"]["trace"].pop())
    reject(lambda w: w[cubic]["branch"].reverse())
    reject(lambda w: w[cubic]["effects"][0].__setitem__(0, -5))
    reject(lambda w: w[cubic]["penalties"].__setitem__(0, 123))
    # The v2 equivalence check ignores the order of the final snapshot.
    # Changing this order can affect guard and centre selection in v3.
    reject(lambda w: w[cubic]["cleanup"]["formula"]["clauses"].reverse())
    action = dict(kind="try", program=dict(by="first", index=0, op="assign-both"))
    rejected(lambda: replay(dict(tree, extension=action), point, actual))
    return result


def short_checks(out, free, control, *, incidence=False, marked=False):
    from visualizer.priority import table

    profile = "marked" if marked else ("incidence" if incidence else "short")
    source = out/("priority-"+profile)
    cfg, tree, report = checked(source)
    require(report["status"] == "conditional" and "dual" not in report, "wrong short system status")
    count = {"short": 682, "incidence": 694, "marked": 827}[profile]
    require(report["short_scenarios"] == count and Fraction(report["short_maximum"]) <= 1,
            "incomplete width split")
    view = table(tree["control"], tree["short"])
    rows = view["branches"]
    require(len(rows) == count and rows[0]["id"] in report["active"] and
            rows[0]["exact"] == report["short_maximum"] and
            sorted(view["exclusions"]) == report.get("incidence_exclusions", []),
            "wrong Priority display")
    require(Fraction(report["fitted"]) <= Fraction("1.30269") < Fraction(control["fixed"]["lower"]),
            "missing improvement over the fixed system")
    interval = report["short_interval"]
    extra = {}
    if marked:
        family, size = "marked", 4
        lower, upper = "1.299671708571616", "1.299671708571617"
        require(report["five_preference"][:2] == ["unit", "collision"] and len(report["five_orders"]) == 6 and
                Fraction(report["fitted"]) < Fraction(13, 10), "missing signed-unit refinement")
        extra["attainment"] = attainment_checks(tree, report)
    elif incidence:
        family, size = "incidence", 4
        lower, upper = "1.302613725150942", "1.302613725150943"
        require(report["incidence_exclusions"] == ["cubic-unit/4/3"] and
                report["private_short_loss_per_drop"] == 2, "wrong incidence assumptions")
    else:
        family, size = "short-clause", 5
        lower, upper = "1.302687687283004", "1.302687687283005"
    require(interval["scope"] == f"fixed {family} envelope only" and len(interval["support"]) == size and
            Fraction(interval["lower"]) == Fraction(lower) and
            Fraction(interval["upper"]) == Fraction(report["fitted"]) == Fraction(upper),
            "wrong short system interval")
    require(tree["control"][0]["policy"] == free["control"][0]["policy"], "different fallback dispatcher")
    with (out/"priority-free/effects.jsonl").open() as six, (source/"effects.jsonl").open() as extended:
        for old, new in zip(map(read_json, six), map(read_json, extended), strict=True):
            require(old["program"] == new["program"], "different short program catalogue")
            for name, powers in new["effects"].items():
                projected = None if powers is None else [p[:6] for p in powers]
                require(projected == old["effects"][name] and
                        (powers is None or all(len(p) == 7+int(marked) for p in powers)), "inconsistent short effects")
    require((out/"priority-free/trial-cleanups.jsonl").read_bytes() ==
            (source/"trial-cleanups.jsonl").read_bytes(), "changed short cleanup witnesses")

    def reject(edit):
        broken = deepcopy(tree["short"])
        edit(broken)
        rejected(lambda: replay_short(broken, tree["control"], incidence=incidence, marked=marked))

    def joint(proof):
        return next(b["scenarios"] for b in proof["branches"] if len(b["scenarios"]) > 1)

    reject(lambda p: p["branches"].pop())
    reject(lambda p: joint(p).pop())
    reject(lambda p: joint(p)[0]["long_removed"].__setitem__(1, 123))
    reject(lambda p: joint(p)[0]["powers"][0].pop())
    reject(lambda p: p["bases"].update(D=[1, 1]))
    reject(lambda p: p["induction"].popitem())
    reject(lambda p: p["support"]["weights"].popitem())
    reject(lambda p: p["support"].update(lower=[2, 1]))
    reject(lambda p: p["support"].update(kind="dual"))
    rejected(lambda: replay_short(tree["short"], tree["control"], incidence=not incidence))
    if incidence:
        def case(proof, name):
            return next(c for c in proof["branches"] if c["id"].startswith(name))

        reject(lambda p: case(p, "cubic-unit/4/3").pop("exclusion"))
        reject(lambda p: case(p, "cubic-unit/4/3")["exclusion"]["demands"].pop())
        reject(lambda p: case(p, "cubic-branch/4/3")["scenarios"][0]["powers"][0].__setitem__(4, 0))
        reject(lambda p: case(p, "singleton-branch/6/1")["scenarios"][0].update(survivors=0))
    if marked:
        rejected(lambda: replay_short(tree["short"], tree["control"], incidence=True))
        reject(lambda p: p["selection"]["order"].reverse())
        reject(lambda p: p["selection"]["trials"].pop())
        reject(lambda p: p["bases"].update(E=[1, 2]))
        reject(lambda p: p["induction"]["marks"].pop())
        reject(lambda p: p["induction"]["private-0-2"].pop())
        reject(lambda p: case(p, "five-32/3/2")["scenarios"].pop())
        reject(lambda p: case(p, "five-32/3/2")["scenarios"][0]["powers"][0].__setitem__(7, 3))
        reject(lambda p: case(p, "five-32/4/2")["scenarios"][0]["powers"][0].__setitem__(7, 0))
        reject(lambda p: case(p, "four-rare/5/2")["scenarios"][0].update(part="no-contact"))
        last = case(tree["short"], "singleton-branch/8/1")["scenarios"][-1]
        require(last["part"] == "wide/lost=7,0" and last["powers"][0] == [-8, -7, -1, -1, 0, 0, -1, 0],
                "missing seven-slot packing")
        reject(lambda p: case(p, "singleton-branch/8/1")["scenarios"].pop())
    # The reference certificate stays at a feasible six-dimensional point
    # even if the request itself lies below the old lower endpoint.
    tighter = dict(tree, working=tree["control"])
    target = "12997/10000" if marked else ("65131/50000" if incidence else "130269/100000")
    result = verify(certificate(dict(cfg, target=target), tighter).splitlines())
    require(result["working_q"] == report["control_q"] and result["fitted"] == report["fitted"],
            "wrong separation between target and reference")
    impossible = "129967/100000" if marked else "13/10"
    rejected(lambda: verify(certificate(dict(cfg, target=impossible), tighter).splitlines()))
    return tree, dict(fitted=report["fitted"], interval=interval, maximum=report["short_maximum"], active=report["active"],
                      scenarios=report["short_scenarios"], oracle=500, **extra)


def isolated_priority(out):
    """Replay both control and extension without search, fixtures or solvers."""
    sources = {
        "": "verify_certificate_v3.py",
        "synthesis": "__init__.py language.py io.py",
        "priority": "__init__.py format.py",
        "profiles": "weighted_priority.json priority_lemmas.json",
        "verifier": "__init__.py check.py formula.py refine.py semantic.py",
        "verifier/v2": "__init__.py fold.py weighted_dispatch.py weighted_state.py tangent.py",
        "verifier/v3": "__init__.py decision.py priority.py short.py incidence.py marked.py trials.py attainment.py",
    }
    results = {}
    with TemporaryDirectory() as work:
        folder = Path(work)
        for directory, files in sources.items():
            (folder/directory).mkdir(parents=True, exist_ok=True)
            for name in files.split():
                shutil.copyfile(ROOT/directory/name, folder/directory/name)
        for policy in ("free", "compatibility", "short", "incidence", "marked"):
            source = out/("priority-"+policy)
            for name in ("config.json", "proof.jsonl", "effects.jsonl", "trial-cleanups.jsonl"):
                shutil.copyfile(source/name, folder/name)
            data = subprocess.check_output([sys.executable, "-E", "-S", "verify_certificate_v3.py",
                "proof.jsonl", "--config", "config.json", "--summary", "--trials", ".",
                "--report", "audit.json"], cwd=folder)
            result = json.loads(data)
            require(result["status"] == "conditional" and result["open"] == 0, "isolated replay failed")
            trials = result["trials"]
            require(trials["programs"] == 5361 and trials["applications"] == 17164 and
                    trials["rejected"] == 9641, "wrong catalogue or guards")
            with (source/"history.jsonl").open() as history:
                # The isolated verifier saw no search history. Compare it
                # to the independently reconstructed nondominated sets.
                pareto = {row["sample"]: sorted(p["effects"] for p in row["pareto"])
                          for row in map(json.loads, history) if row["kind"] == "joint-frontier"}
            require(trials["pareto"] == {k: dict(size=len(v), sha256=digest(v)) for k, v in pareto.items()},
                    "wrong set of nondominated effects")
            shutil.copyfile(folder/"audit.json", source/"audit.json")
            results[policy] = dict(fitted=result["fitted"], trials=trials)
    return results


def coupled(out):
    solver = MinOnes(ROOT/"obj/minones/proof.jsonl", coupled=out/"blind/coupled/proof.jsonl")
    original = read_cnf(ROOT/"tests/fixtures/minones/coupled.cnf")
    count = 0
    for consequence in (2, 3, 5, 6, 7, 9):
        rows = original[:-1]+[[-1, -4, consequence]]
        for k in range(5):
            stats = Counter()
            answer = solver.solve(rows, k, stats)
            require(stats["coupled"], "the test never reached the new rule")
            possible = any(satisfied(rows, set(on)) for i in range(k+1) for on in combinations(range(1, 10), i))
            require((answer is not None) == possible, "coupled alias mismatch")
            count += 1
    return dict(oracle=count)


def ablation(out):
    from visualizer.ablation import page

    data = json.loads((out/"ablation/report.json").read_text())
    require(len(data["series"]) == 21 and data["source_classes"] == 18, "missing ablations")
    require((out/"ablation/index.html").read_text(encoding="utf-8") == page(data), "outdated ablation view")
    for name, classes in data["classwise"].items():
        for key, info in classes.items():
            require(info["optimization"] == "optimal-on-declared-bench", "unfinished classwise optimization")
            require(Fraction(info["cost"]) <= Fraction(data["series"][name][key]["cost"]), "classwise optimum")
            require((out/"ablation"/info["candidate"]).exists(), "no class witness")
    for tag in ("B-frozen", "D-frozen", "D-frozen-without-empty-tail", "D-frozen-without-expose-neighbour"):
        cfg = read_json((out/"ablation"/tag/"config.json").read_text())
        if tag == "B-frozen":
            skeleton = cfg["fixed"]
        else:
            require(cfg["fixed"] == skeleton, "changed frozen classifier")
    for tag in ("C", "D", "D-fold", "D-frozen", "D-fixed", "D-range"):
        for key, info in data["classwise"][tag].items():
            effects = info["without"]
            require(set(effects) == {"empty-tail", "expose-neighbour"}, "missing observation controls")
            regressed = {op for op, entry in effects.items() if Fraction(entry["cost"]) > Fraction(info["cost"])}
            require(regressed == set(info["necessary_for_optimum"]), "wrong scoped necessity")
            if not regressed:
                continue
            example = info["useful_example"]
            op = info["first_useful"]["op"]
            baseline = data["classwise"][tag+"-without-"+op][key]
            require(op in regressed and Fraction(example["cost"]) <= Fraction(info["cost"]) and
                    Fraction(example["without"]) <= Fraction(baseline["cost"]) and
                    all(s.get("op") != op for s in example["path_without"]), "wrong paired witness")
            for trace, price in (("path", "cost"), ("path_without", "without")):
                drops = example[trace][-1]["drops"]
                require(sum(Fraction(data["q"])**-d for d in drops) == Fraction(example[price]),
                        "wrong paired cost")
    return dict(classes=data["source_classes"], series=len(data["series"]), verdicts=sum(
        len(x) for x in data["classwise"].values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis")
    args = parser.parse_args()
    start = time.monotonic()
    out = args.out
    cfg, tree, root = checked(out/"blind/root")
    require(root["full_synthesis"] and not root["manual"] and root["status"] == "verified"
            and not root["lemmas"] and not cfg["terminals"], "unexpected blind root dependency")
    other, alternate, comparison = checked(out/"blind/root-matching")
    require(comparison["full_synthesis"] and comparison["status"] == "conditional" and
            [x["id"] for x in comparison["lemmas"]] == ["matching-v1"], "wrong matching contract")
    coverage = local_paths(cfg, tree, Solver(other, alternate))
    triples, triple_result = triple_checks(out, Solver(cfg, tree))
    _, repaired, partial = checked(out/"one-leaf")
    require(repaired == tree and not partial["full_synthesis"] and partial["manual"], "partial reconstruction")
    split_cfg, split, summary = checked(out/"components")
    require(summary["full_synthesis"] and summary["maximum"] == root["maximum"] and
            summary["status"] == "verified" and split["next"] == tree, "wrong connected case")
    free, control = priority_checks(out)
    short, short_result = short_checks(out, free, control)
    refined, incidence = short_checks(out, free, control, incidence=True)
    marked, signed = short_checks(out, free, control, incidence=True, marked=True)
    control["isolated"] = isolated_priority(out)
    with (Priority(free) as priority, Priority(short) as improved,
          Priority(refined) as precise, Priority(marked) as counted):
        weighted_result = weighted(out, cfg, tree, (priority, improved, precise, counted), 311, triples)
        rings = ring_checks((improved, precise, counted), Solver(split_cfg, split))
        short_result["rings"] = incidence["rings"] = signed["rings"] = rings
    weighted_result.update(local_paths=coverage, status=root["status"], maximum=root["maximum"],
                           manual_fraction=root["manual_fraction"], leaves=len(root["leaves"]))
    result = dict(weighted=weighted_result, priority=control, short=short_result, incidence=incidence, marked=signed,
                  coupled=coupled(out), triples=triple_result, finite=finite(out, Solver(cfg, tree), triples),
                  ablation=ablation(out), seconds=time.monotonic()-start)
    save(out/"long-report.json", result)
    for key in ("short", "incidence", "marked"):
        row = result[key]
        result[key] = dict(fitted=row["fitted"], fixed_lower=row["interval"]["lower"],
                           scenarios=row["scenarios"], rings=row["rings"])
    print(json.dumps(dict(result, priority=dict(fitted=control["fitted"],
        fixed_lower=control["fixed"]["lower"], active=control["active"], programs=control["programs"]))))


if __name__ == "__main__":
    main()
