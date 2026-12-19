"""Re-run the same normalized source classes with predicates, inspection and fold."""
import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import time

from synthesis.finite import images, pair_fold, route, substitute
from synthesis.io import publish, save
from synthesis.language import ROOT, encode, normalize, read_json, require
from synthesis.weighted import Solver, dispatch
from visualizer.ablation import page
from .synthesize import run
from .synthesis.finite import universe
from .synthesis.failures import wcnf


def freeze(node):
    if node["kind"] == "test":
        return dict(node, yes=freeze(node["yes"]), no=freeze(node["no"]))
    if node["kind"] == "select":
        return dict(node, next=freeze(node["next"]))
    if node["kind"] == "impossible":
        return node
    return dict(kind="local-hole")


def specialize(fixed, source):
    """Prune only branches unreachable in this specific original class."""
    traces = []
    for _, rows, _ in source:
        trail = []
        dispatch(fixed, rows, lambda e, **kw: trail.append(kw["result"]) if e == "test" else None)
        traces.append(trail)

    def visit(node, paths):
        if not paths:
            return dict(kind="impossible")
        if node["kind"] == "select":
            return dict(node, next=visit(node["next"], paths))
        if node["kind"] == "test":
            return dict(node, yes=visit(node["yes"], [p[1:] for p in paths if p[0]]),
                        no=visit(node["no"], [p[1:] for p in paths if not p[0]]))
        return node

    return visit(fixed, traces)


def shape(rows):
    occ = Counter(l for c, _ in rows for l in c)
    return sorted(sorted([occ[x], occ[-x]], reverse=True) for x in set(map(abs, occ)))


def inputs(domain):
    for n, m in product(domain["variables"], domain["clauses"]):
        clauses = list(universe(n, domain["width"]))
        if domain["repeats"]:
            choices = combinations_with_replacement(product(clauses, domain["weights"]), m)
        else:
            choices = (tuple(zip(f, weights)) for f in combinations(clauses, m)
                       for weights in product(domain["weights"], repeat=m))
        for rows in choices:
            occ = Counter(x for c, _ in rows for x in c)
            if any(not occ[x] or not occ[-x] or occ[x]+occ[-x] < 3 for x in range(1, n+1)):
                continue
            # This class and this oracle do not depend on the policy under test.
            shapes = shape(rows)
            if "signature" in domain and shapes != domain["signature"]:
                continue
            key = f"m={m}/"+",".join(f"{p}+{b}" for p, b in shapes)
            best = max(sum(w for c, w in rows if not set(signs).isdisjoint(c))
                       for signs in product(*[(i, -i) for i in range(1, n+1)]))
            yield key, rows, best


def measure(tree, source, q):
    path = []
    node, rows, names = route(tree, source, lambda event, **info: path.append(dict(event=event, **info)))
    if node["kind"] == "pair-fold":
        _, raw, _, _ = pair_fold(rows, names, node["groups"])
        drops = [len(rows)-len(substitute(raw, {})[1])]
    else:
        drops = [len(rows)-len(substitute(rows, images(group, names))[1]) for group in node["groups"]]
    action = node.get("op", "fold")
    price = sum(q**-d for d in drops)
    path.append(dict(event="action", action=action, names=names, drops=drops))
    return price, path, action


def assess(cfg, tree, source, folder, samples):
    start = time.monotonic()
    q = Fraction(cfg["target"])
    solver = Solver(cfg, tree)
    groups = defaultdict(list)
    for key, rows, reward in source:
        price, path, action = measure(tree, rows, q)
        require(solver.solve(rows)["reward"] == reward, "concrete optimum mismatch")
        groups[key].append((price, path, action, rows))
    result = {}
    for key, examples in sorted(groups.items()):
        hi, trace, _, rows = max(examples, key=lambda x: x[0])
        obligations = sum(p > 1 for p, *_ in examples)
        result[key] = dict(cost=str(hi), closed=hi <= 1, inputs=len(examples), obligations=obligations,
                           worst=trace, actions=dict(Counter(x[2] for x in examples)),
                           first_observation=next((x for x in trace if x["event"] == "inspect"), None))
    bad = [x for g in groups.values() for x in g if x[0] > 1]
    if bad:
        price, path, _, rows = min(bad, key=lambda x: (len(x[3]), sum(len(c) for c, _ in x[3]),
                                                       sum(w for _, w in x[3]), x[3]))
        publish(folder/"minimum.wcnf", wcnf(rows))
        save(folder/"minimum-trace.json", dict(price=str(price), path=path,
                                              minimized_over="bench by m, occurrences, weight, rows"))
    save(folder/"execution.json", dict(seconds=time.monotonic()-start, oracle_checks=len(source),
                                       classes=result))
    samples.update(groups)
    return result


def compare(before, after):
    require(before.keys() == after.keys(), "different source classes")
    detail = {}
    counts = Counter()
    for key, a in before.items():
        b = after[key]
        x, y = Fraction(a["cost"]), Fraction(b["cost"])
        label = ("newly_closed" if x > 1 >= y else "improved" if y < x else
                 "worse" if y > x else "unchanged")
        detail[key] = dict(before=str(x), after=str(y), change=label)
        counts[label] += 1
    return dict(counts={k: counts[k] for k in ("newly_closed", "improved", "worse", "unchanged")}, classes=detail)


def compare_observations(info, original, removed, scoped):
    """Keep class-level necessity distinct from improvement on a particular path."""
    regressed, necessary, useful, comparisons = [], [], [], {}
    for op, (alternative, samples) in removed.items():
        higher = Fraction(alternative["cost"]) > Fraction(info["cost"])
        if higher:
            regressed.append(op)
            if scoped and alternative["optimization"] == info["optimization"] == "optimal-on-declared-bench":
                necessary.append(op)
        counts = Counter()
        for (price, path, _, rows), (other, trace, _, same) in zip(original, samples, strict=True):
            require(rows == same, "different inputs after disabling an observation")
            counts["saved" if price < other else "lost" if price > other else "equal"] += 1
            if not higher or price >= other:
                continue
            for index, step in enumerate(path):
                if step["event"] == "inspect" and step["op"] == op:
                    evidence = dict(input=rows, cost=str(price), without=str(other),
                                    path=path, path_without=trace)
                    useful.append((index, price-other, op, step, evidence))
                    break
        comparisons[op] = dict(cost=alternative["cost"], **{k: counts[k] for k in ("saved", "lost", "equal")})
    info.update(regressed_without=regressed, without=comparisons, first_useful=None)
    if scoped:
        info["necessary_for_optimum"] = necessary
    if useful:
        # Earliest distinguishing observation, largest saving on a tie.
        *_, step, example = min(useful, key=lambda x: x[:3])
        info.update(first_useful=step, useful_example=example)


def experiments(template, out):
    cfg = normalize(template)
    require(cfg["domain"]["kind"] == "finite" and cfg["mode"] == "optimize",
            "ablation needs a finite optimization config")
    source = list(inputs(cfg["domain"]))
    series, summary, classwise = {}, {}, {}
    original = defaultdict(list)
    for entry in source:
        original[entry[0]].append(entry)
    expanded = [a for a in cfg["actions"] if a != "fold"]

    def trial(name, predicates, inspect, actions, fixed=None):
        samples, scoped_samples = {}, {}
        data = dict(cfg, predicates=predicates, inspect=inspect, actions=actions)
        if fixed is not None:
            data["fixed"] = fixed
        data = normalize(data)
        folder = out/name
        report = run(data, folder)
        require(report["maximum"] is not None, f"{name} has no complete candidate within the budget")
        require(report["inputs"] == len(source), "bench mismatch")
        tree = read_json((folder/"candidate.jsonl").read_bytes().splitlines()[1])["tree"]
        series[name] = assess(data, tree, source, folder, samples)
        require(max(Fraction(r["cost"]) for r in series[name].values()) == Fraction(report["maximum"]),
                "wrong measured frontier")
        summary[name] = {k: report[k] for k in ("status", "maximum", "nodes", "inputs", "optimization")}
        # A global minimax optimum can sacrifice a particular source class.
        # Obtain the actual optimum given that class in a separate experiment.
        classwise[name] = {}
        for index, (key, members) in enumerate(sorted(original.items())):
            sample = members[0][1]
            signature = shape(sample)
            domain = dict(data["domain"], signature=signature, variables=[len(signature)], clauses=[len(sample)])
            scoped = dict(data, domain=domain)
            if fixed is not None:
                scoped["fixed"] = specialize(fixed, members)
            scoped = normalize(scoped)
            directory = folder/"classes"/str(index)
            result = run(scoped, directory)
            require(result["maximum"] is not None, f"{name}, {key} has no complete candidate within the budget")
            decision = read_json((directory/"candidate.jsonl").read_bytes().splitlines()[1])["tree"]
            info = assess(scoped, decision, members, directory, scoped_samples)[key]
            require(info["inputs"] == result["inputs"] and info["cost"] == result["maximum"],
                    "incorrect class-scoped price")
            classwise[name][key] = dict(info, optimization=result["optimization"],
                                        candidate=str((directory/"candidate.jsonl").relative_to(out)))
        return tree["tree"], (samples, scoped_samples)

    def observed_trial(name, tests, actions, fixed=None):
        _, before = trial(name, tests, observed, actions, fixed)
        omitted = {}
        for op in observed:
            variant = f"{name}-without-{op}"
            _, after = trial(variant, tests, [i for i in observed if i != op], actions, fixed)
            omitted[op] = variant, after
        for i, results in enumerate((series, classwise)):
            for key, info in results[name].items():
                removed = {op: (results[variant][key], after[i][key])
                           for op, (variant, after) in omitted.items()}
                compare_observations(info, before[i][key], removed, results is classwise)

    predicates = cfg["predicates"]
    observed = cfg["inspect"]
    trial("A", [], [], ["assign-both"])
    base, _ = trial("B", predicates, [], ["assign-both"])
    observed_trial("C", [], expanded)
    observed_trial("D", predicates, expanded)
    skeleton = freeze(base)
    trial("B-frozen", predicates, [], ["assign-both"], skeleton)
    observed_trial("D-frozen", predicates, expanded, skeleton)
    for name, levels in (("D-fixed", [6]), ("D-range", list(range(3, 9)))):
        family = deepcopy(predicates)
        for p in family:
            if (p["scope"], p["field"], p["op"]) == ("exists-variable", "degree", ">="):
                p["values"] = levels
                break
        else:
            family.append(dict(scope="exists-variable", field="degree", op=">=", values=levels))
        observed_trial(name, family, expanded)
    observed_trial("D-fold", predicates, expanded+["fold"])
    pairs = [("A", "B"), ("A", "C"), ("B", "D"), ("B-frozen", "D-frozen"),
             ("D-fixed", "D-range"), ("D", "D-fold")]
    report = dict(source_classes=len(series["A"]), domain=cfg["domain"], limits=cfg["limits"],
                  q=cfg["target"], select=cfg["select"], summary=summary, series=series,
                  comparisons={a+" to "+b: compare(series[a], series[b]) for a, b in pairs},
                  classwise=classwise,
                  classwise_comparisons={a+" to "+b: compare(classwise[a], classwise[b]) for a, b in pairs},
                  scope="series uses one policy per bench. classwise reoptimizes given each original signature")
    save(out/"report.json", report)
    publish(out/"index.html", page(report))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, default=ROOT/"experiments/ablation.json")
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis/ablation")
    args = parser.parse_args()
    result = experiments(read_json(args.config.read_text()), args.out)
    print(encode(result["summary"]))
