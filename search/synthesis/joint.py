"""Alternate finite policy improvement and rationally checked measure fitting.

The fixed proof remains the fallback for every input outside the guard.
Concrete feature changes are joint scenarios, never universal bounds.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from priority.generate import generate
from priority.solve import Solver, read_wcnf
from search.optimize import fit
from synthesis.io import publish, save
from synthesis.language import ROOT, SHORT_MEASURE, digest, encode, registry, tests
from synthesis.priority import alternatives, apply, centres, choose, cost, matrix, scenario
from synthesis.weighted import feature, positions, test
from verifier.v2 import PRIORITY_PROFILE, verify

from .contacts import hypotheses
from .core import Plan, combine, frontier, observation, unresolved
from .finite_local import fold_groups, images

EXE = ROOT/"maxsat_prover"


def stream(rows):
    return "".join(encode(r)+"\n" for r in rows).encode()


def extension_size(node):
    if node["kind"] == "test":
        return 1+extension_size(node["yes"])+extension_size(node["no"])
    size = 1
    step = node.get("program")
    while step:
        size += 1
        step = step.get("then")
    return size


def control(point, dual=None):
    rows = list(generate(EXE, point[0], coefficients=point[1:]))
    if dual is not None:
        rows.insert(-1, dual)
    data = stream(rows)
    report, _ = verify(data.splitlines(), PRIORITY_PROFILE)
    return rows, report


@lru_cache(None)
def covers(pattern):
    """Inclusion-minimal legal covers on a signed two-column block."""
    true = [{j for j, (p, n) in enumerate(pattern)
             if p == (1 if row & 1 else -1) or n == (1 if row & 2 else -1)} for row in range(4)]
    groups = [tuple(r for r in range(4) if bits >> r & 1) for bits in images(2)]
    def covered(family):
        return all(any(old <= true[r] for g in family for r in g) for old in true)
    result = []
    for k in range(1, 5):
        for subset in combinations(groups, k):
            if covered(subset) and not any(set(old) <= set(subset) for old in result):
                result.append(subset)
    return result


def programs(f, cfg):
    limits = cfg["limits"]
    for by in cfg["select"]:
        for i, x in enumerate(centres(f, by)[:limits["centres"]]):
            centre = dict(by=by, index=i)
            if "assign-both" in cfg["actions"]:
                yield dict(centre, op="assign-both")
            if "unit-dominance" in cfg["actions"]:
                for sign in (-1, 1):
                    yield dict(centre, op="unit-dominance", sign=sign)
            if "table" in cfg["actions"] and "boundary" in cfg["inspect"] and limits["inspections"]:
                yield dict(centre, op="table", boundary=limits["boundary"])
            if ("expose-neighbour" not in cfg["inspect"] or not limits["inspections"] or
                    limits["variables"] < 2):
                continue
            slots = [c for c, _ in f if x in c or -x in c]
            for site, clause in enumerate(slots):
                for other, y in enumerate(v for v in clause if abs(v) != abs(x)):
                    view = dict(centre, site=site, other=other)
                    if "assign-both" in cfg["actions"]:
                        yield dict(view, op="neighbour")
                    if "minority" in cfg["actions"] and -x in clause and sum(-x in c for c in slots) == 1:
                        yield dict(view, op="minority")
                    pattern = matrix(f, x, y)
                    if "group-cover" in cfg["actions"]:
                        for groups in covers(pattern):
                            yield dict(view, op="group-cover", groups=groups)
                    if "fold" in cfg["actions"] and (groups := fold_groups(pattern)) is not None:
                        yield dict(view, op="fold", matrix=list(map(list, pattern)), groups=groups)


class Recorder(Solver):
    recording = None

    def clean(self, rows, first=()):
        result = super().clean(rows, first)
        if self.recording is not None:
            self.recording.append(self.last)
        return result

    def cleanup(self, rows):
        price, child = self.clean(rows)
        return price, child, self.last

    def branch(self, f):
        obs = {}
        self.recording = []
        name, children = self.step(f, observation=obs)
        traces, self.recording = self.recording, None
        changes = scenario(f, children, self.bases)
        if len(traces) != 2 or "assignments" not in obs:
            raise ValueError(f"{name} has no binary split")
        return children, dict(branch=obs["assignments"], steps=traces, effects=changes,
                              penalties=[v for v, _ in children])

    def split(self, f, control):
        children, evidence = self.branch(f)
        supporting = [r["id"] for r in control if r["kind"] == "branch" and
                      [tuple(e["powers"]) for e in r["effects"]] == [e[:6] for e in evidence["effects"]]]
        if not supporting:
            raise ValueError("no matching active row for comparison")
        return children, dict(evidence, support=supporting)

    def example(self, source, control, repeat):
        _, f = self.clean(source)
        initial = self.last
        children, evidence = self.split(f, control)
        if repeat:
            frontier, branches = [], []
            for paid, child in children:
                more, continuation = self.split(child, control)
                branches.append(continuation)
                frontier.extend((paid+delta, residual) for delta, residual in more)
            evidence["repeat"] = dict(continuations=branches, effects=scenario(f, frontier, self.bases),
                                      penalties=[v for v, _ in frontier])
        return f, dict(evidence, source=source, cleanup=initial)

    def witness(self, f, program):
        children, proof = apply(f, program, self.cleanup, record=True)
        return dict(program=program, steps=proof, effects=scenario(f, children, self.bases),
                    penalties=[v for v, _ in children])

    def attainment(self, section, extension):
        """Match concrete post-search executions to every row of a new tangent.

        A price-dependent guard failure is insufficient: changing the
        coefficients might enable the program. Only exhibit failures before
        the mass test. Other configurations can have a different tangent or
        classifier, in which case the abstract interval still stands alone.
        """
        from .short import label
        support = section.get("support", {}).get("weights", {})
        wanted = {name: case["powers"] for row in section["branches"] for case in row["scenarios"]
                  if (name := label(row["id"], case)) in support}
        if not wanted:
            return {}
        attained = {}
        for path in sorted((ROOT/"tests/fixtures/priority").glob("attain-*.wcnf")):
            source = read_wcnf(path)
            _, parent, initial = self.cleanup(source)
            guard = choose(extension, parent)
            trace = None
            if guard and (steps := alternatives(parent, guard)):
                if guard["op"] != "assign-both" or "then" not in guard:
                    continue
                _, residual, trace = self.cleanup(steps[0][1])
                if residual:
                    continue
            _, evidence = self.branch(parent)
            for name, powers in wanted.items():
                if encode(powers) == encode(evidence["effects"]):
                    attained[name] = dict(evidence, source=source, cleanup=initial, trial=trace)
        return attained if attained.keys() == support.keys() else {}


def dominates(a, b):
    # Sufficient coefficient-independent order for q > 1, all auxiliary
    # bases below one. Keep incomparable effects and unmatched arities.
    return len(a) == len(b) and all(x[0] <= y[0] and all(i >= j for i, j in zip(x[1:], y[1:]))
                                   for x, y in zip(a, b))


def pareto(points):
    best = {}
    for program, effects in points:
        key = tuple(sorted(effects))
        if key in best or any(dominates(old, key) for old in best):
            continue
        best = {old: p for old, p in best.items() if not dominates(key, old)}
        best[key] = program
    return [dict(effects=effect, program=p) for effect, p in best.items()]


class Actions:
    def __init__(self, budget, solver, corpus):
        self.budget = budget
        cfg = budget.config
        self.corpus = corpus
        self.categories = set(cfg["actions"])
        if "assign-both" in cfg["actions"]:
            self.categories.update(("neighbour", "two-step"))
        self.effects = {name: {} for name in corpus}
        self.programs = {}
        self.baseline = {name: info["effects"] for name, (_, info) in corpus.items()}
        traces = {}

        @lru_cache(1024)
        def cleaned(raw):
            paid, child = solver.clean(raw)
            # One independently replayable cleanup per raw residual. Many
            # different signed products produce the same residual.
            traces[digest(raw)] = solver.last
            return paid, child, None

        # The same compiled action is evaluated on every input. Cache the
        # incidence transitions, never costs evaluated at the current point.
        pool = {encode(p): p for f, _ in corpus.values() for p in programs(f, cfg)}
        if cfg["limits"]["branch_depth"] and "assign-both" in cfg["actions"]:
            for by in cfg["select"]:
                for program in list(pool.values()):
                    if program["op"] == "assign-both":
                        p = dict(program, then=dict(op="assign-both", by=by, index=0))
                        pool[encode(p)] = p
        for key in sorted(pool):
            program = pool[key]
            if not budget.enter("priority", program):
                continue
            self.programs[key] = program
            for name, (f, _) in corpus.items():
                trial = apply(f, program, cleaned)
                if trial is None:
                    continue
                children, _ = trial
                self.effects[name][key] = scenario(f, children, solver.bases)
        for name, effects in self.effects.items():
            candidates = [(self.programs[k], point) for k, point in effects.items()]
            kept = pareto(candidates)
            budget.record(kind="joint-frontier", sample=name, support=corpus[name][1]["support"],
                          baseline=self.baseline[name], variants=len(effects), pareto=kept,
                          by_action=dict(Counter(("two-step" if "then" in p else p["op"]) for p, _ in candidates)))
        # Preserve joint effects across the whole corpus. A program dominated
        # on one input may still be necessary on another at the same leaf.
        publish(budget.out/"effects.jsonl", stream(
            dict(program=program, effects={name: table.get(key) for name, table in self.effects.items()})
            for key, program in self.programs.items()))
        publish(budget.out/"trial-cleanups.jsonl", stream(
            dict(input=key, cleanup=traces[key]) for key in sorted(traces)))

    def improve(self, point):
        cfg = self.budget.config
        costs = {name: {k: cost(point, es) for k, es in table.items()}
                 for name, table in self.effects.items()}
        for name, values in costs.items():
            values[None] = cost(point, self.baseline[name])

        def answer(name, atom):
            rows = self.corpus[name][0]
            if atom[0] == "formula":
                return test(len(rows), atom[2], atom[3])
            occ = positions(rows)
            return any(test(feature(rows, occ, x, atom[1]), atom[2], atom[3]) for x in occ)

        @lru_cache(None)
        def visit(names, left):
            common = set.intersection(*(set(costs[n]) for n in names))
            price, _, best = min((max(costs[n][key] for n in names),
                                  sum(costs[n][key] for n in names), key or "") for key in common)
            leaf = dict(kind="try", program=self.programs[best]) if best else dict(kind="fallback")
            options = [Plan(price, 1, leaf)]
            if left:
                for atom in tests(cfg):
                    yes = tuple(n for n in names if answer(n, atom))
                    no = tuple(n for n in names if n not in yes)
                    if yes and no:
                        children = [visit(s, left-1) for s in (yes, no)]
                        options.extend(combine(children, lambda parts: observation(
                            dict(kind="test", test=list(atom), yes=parts[0].node, no=parts[1].node), parts)))
            return frontier(options)

        return visit(tuple(self.corpus), cfg["limits"]["tests"])[0].node

    def terms(self, extension):
        extra = {}
        for name, (f, _) in self.corpus.items():
            program = choose(extension, f)
            if program is not None:
                extra["guard/"+name] = self.effects[name][encode(program)]
        return extra

    def comparisons(self, point, extension):
        result = {}
        for name, (f, original) in self.corpus.items():
            best = {}
            for key, effects in self.effects[name].items():
                p = self.programs[key]
                category = "two-step" if "then" in p else p["op"]
                price = cost(point, effects)
                if category not in best or price < Fraction(best[category]["price"]):
                    best[category] = dict(program=p, effects=effects, price=str(price))
            program = choose(extension, f)
            chosen = self.effects[name][encode(program)] if program is not None else original["effects"]
            result[name] = dict(baseline=str(cost(point, original["effects"])), chosen=str(cost(point, chosen)),
                                alternatives=best, program=program, effects=chosen,
                                no_admissible_trial=sorted(self.categories-best.keys()))
            if "repeat" in original:
                result[name]["repeat"] = dict(effects=original["repeat"]["effects"],
                    price=str(cost(point, original["repeat"]["effects"])))
        return result


def synthesize(budget):
    cfg, out = budget.config, budget.out
    free = cfg["domain"]["policy"] == "free"
    short = cfg["measure"] == SHORT_MEASURE
    refinements = {key: cfg["domain"].get(key, False) for key in ("incidence", "marked")}
    required = set(registry("priority"))
    if not required <= set(cfg["lemmas"]):
        return unresolved("missing-lemma", lemmas=sorted(required-set(cfg["lemmas"])),
                          implication="exact (5,1) with two contacts implies an alternative single contact")
    if not budget.enter("priority-system", ["fit-measure"]):
        return unresolved("state-limit")
    # Enumerate both orders before consulting the compatibility certificate
    # or the old counterexample.
    orders = list(hypotheses())
    for item in orders:
        budget.record(kind="contact-order", **item)
    proved = next((h for h in orders if h["closed"]), None)
    if not proved:
        return unresolved("missing-implication", trials=orders)
    from search.witness import ring
    from .contact_witness import counterexample
    order = proved["order"]
    q = Fraction(cfg["target"])
    fixed, dual, cuts = fit(EXE)
    if fixed[0] > q and not short:
        return unresolved("fixed-system-budget", supported=str(fixed[0]), requested=str(q))
    # A new measure may be asked for a target below the old system's
    # interval. Its reference certificate still needs a feasible base.
    working_q = max(q, fixed[0])
    working, _ = control([working_q, *fixed[1:]])
    optimum, original = control(fixed, dual)
    publish(out/"working.jsonl", stream(working))
    publish(out/"fixed-system.jsonl", stream(optimum))
    budget.record(kind="fixed-system", interval=original["dual"], active=original["tightest"],
                  coefficients=list(map(str, fixed)), iterations=cuts)
    chosen, summary = control(fixed) if free else (optimum, original)
    point, section = fixed, {}
    fallback = Fraction(*summary["maximum"])
    if short:
        from .short import fit_short
        point, proof, prices, history = fit_short(EXE, chosen, fixed, **refinements)
        section = dict(short=proof)
        fallback = max(prices.values())
        budget.record(kind="short-clauses", coefficients=list(map(str, point)), iterations=history)
    five_order = ()
    if refinements["marked"]:
        five_order = proof["selection"]["order"]
        budget.record(kind="five-order", **proof["selection"])
    with Recorder(contact_order=order, bases=tuple(point), five_order=five_order) as solver:
        failure = counterexample(solver, orders, point)
        if failure is not None:
            publish(out/"priority-counterexample.wcnf", failure.pop("wcnf"))
            save(out/"priority-counterexample.json", failure)
            budget.record(kind="counterexample", **failure)
        sources = {name: read_wcnf(ROOT/"tests/fixtures/priority"/(name+".wcnf"))
                   for name in ("five-0", "mixed-g5", "cubic-4-3")}
        sources.update({f"ring-{n}": tuple(ring(n)) for n in range(2, cfg["limits"]["ring"]+1)})
        corpus = {name: solver.example(f, optimum, name.startswith("ring-")) for name, f in sources.items()}
        extension = dict(kind="fallback")
        # A cancelled refit can still publish an independently replayable
        # conditional result. Keep the candidate and this checkpoint separate.
        initial = dict(kind="priority", order=order, implications=proved["implications"],
                       working=working, control=chosen, extension=extension,
                       examples={name: dict(evidence, alternatives={}) for name, (_, evidence) in corpus.items()},
                       **section)
        if point[0] <= q:
            budget.checkpoint = Plan(fallback, summary["nodes"], initial)
        actions = Actions(budget, solver, corpus)
        if free:
            # Never carry a tangent from the original constraints into the
            # extended system, including trials that did not improve q.
            incumbent = (point[0], max(cost(point, e) for e in actions.baseline.values()))
            previous = set()
            for iteration in range(cfg["limits"]["rounds"]):
                policy = actions.improve(point)
                if digest(policy) in previous:
                    break
                previous.add(digest(policy))
                extra = actions.terms(policy)
                try:
                    if short:
                        fitted, new_proof, prices, rounds = fit_short(EXE, chosen, point, extra, **refinements)
                        new, check = chosen, summary
                    else:
                        fitted, _, rounds = fit(EXE, extra=extra)
                        new, check = control(fitted)
                    worst = max(cost(fitted, extra.get("guard/"+n, e)) for n, e in actions.baseline.items())
                    if worst > 1:
                        raise ValueError("rounded guarded row exceeds the parent")
                    key = (fitted[0], worst)
                    accept = key <= incumbent
                    budget.record(kind="refit", iteration=iteration, policy=policy, extra=extra,
                                  coefficients=list(map(str, fitted)), iterations=rounds, accepted=accept,
                                  evaluation=actions.comparisons(fitted, policy))
                    if accept:
                        incumbent = key
                        point, chosen, summary, extension = fitted, new, check, policy
                        if short:
                            section = dict(short=new_proof)
                            fallback = max(prices.values())
                        else:
                            fallback = Fraction(*summary["maximum"])
                except ValueError as exc:
                    budget.record(kind="refit", iteration=iteration, policy=policy,
                                  accepted=False, reason=str(exc))
                    break
        comparisons = actions.comparisons(point, extension)
        save(out/"comparison.json", dict(policy=cfg["domain"]["policy"], limits=cfg["limits"],
                                        working=str(working_q), fitted=str(point[0]), examples=comparisons,
                                        fixed_interval=original["dual"], global_optimum=False))
        if point[0] > q:
            return unresolved("short-system-budget", supported=str(point[0]), requested=str(q))
        examples = {}
        for name, (f, evidence) in corpus.items():
            program = choose(extension, f)
            if program is not None:
                evidence["trial"] = solver.witness(f, program)
            evidence["alternatives"] = {op: solver.witness(f, item["program"])
                                        for op, item in comparisons[name]["alternatives"].items()}
            examples[name] = evidence
        # Additional witnesses are only consulted after the last choice of
        # coefficients, classifier and programs. They never enter the corpus.
        if refinements["marked"]:
            attained = solver.attainment(section["short"], extension)
            if attained:
                section["attainment"] = attained
            budget.record(kind="concrete-support", attained=sorted(attained))
    budget.optimization = "interrupted" if budget.pending else ("bounded-alternation" if free else "fixed-system")
    tree = dict(kind="priority", order=order, implications=proved["implications"],
                working=working, control=chosen, extension=extension, examples=examples, **section)
    price = Fraction(1) if extension["kind"] != "fallback" else fallback
    size = summary["nodes"] + (extension_size(extension) if extension["kind"] != "fallback" else 0)
    return Plan(price, size, tree)
