"""Small concrete violations of a candidate's claimed one-step cost.

This diagnostic is run after verification. A failure to find an instance
never discharges a symbolic obligation.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement

from synthesis.io import publish, save
from synthesis.language import TRIPLES, read_json
from synthesis.triples import count
from synthesis.weighted import Neighbourhood, clean, components, dispatch, oriented, positions, restrict
from .finite import universe


def wcnf(rows):
    n = max(abs(x) for c, _ in rows for x in c)
    return f"p wcnf {n} {len(rows)}\n" + "".join(
        " ".join(map(str, (w, *c, 0)))+"\n" for c, w in rows)


def frontier(cfg, tree, rows):
    path, calls = [], []
    triples = cfg["measure"] == TRIPLES
    if triples and clean(rows, degree_three=True)[1] != tuple(rows):
        return None

    def log(event, **details):
        path.append(dict(event=event, **details))

    def stop(residual):
        if triples:
            _, normalized, _ = clean(residual, degree_three=True)
            kept = len(normalized)
            log("normalized-call", drop=len(rows)-kept, change=count(normalized)-count(rows))
        else:
            kept = sum(bool(c) and not any(-x in c for x in c) for c, _ in residual)
        calls.append(len(rows)-kept)
        return 0, {}

    domain = cfg["domain"]
    occ = positions(rows)
    if domain["kind"] == "template":
        for x in sorted(occ, key=lambda v: (abs(v), v < 0)):
            if (len(occ[x]), len(occ[-x])) != (domain["positive"], domain["negative"]):
                continue
            if domain["rare"] != "any" and (len(rows[occ[-x][0]][0]) == 1) != (domain["rare"] == "unit"):
                continue
            if any([len(occ[v]), len(occ[-v])] not in domain["neighbours"]
                   for v in occ if abs(v) != abs(x)):
                return None
            log("centre", variable=x)
            local = Neighbourhood(rows, x, domain["order"], log)
            local.execute(local.inspect(tree), stop)
            return calls, path
        return None
    if tree["kind"] == "components":
        blocks = list(components(rows))
        if len(blocks) > 1:
            log("components", sizes=[len(g) for _, g in blocks])
            return [len(rows)-len(g) for _, g in blocks], path
        tree = tree["next"]
    node, v = dispatch(tree, rows, log)
    if node["kind"] == "terminal":
        return None
    x = oriented(v, occ)
    if node["kind"] == "assign-both":
        log("action", rule="assign-both", pivot=x)
        for literal in (x, -x):
            stop(restrict(rows, [literal])[1])
    else:
        p, n = node["degree"]
        local = Neighbourhood(rows, x, [1]*p+[-1]*n, log)
        local.execute(local.inspect(node["proof"]), stop)
    return calls, path


def small_violation(cfg, tree):
    q = Fraction(cfg["target"])
    for m in range(3, 7):
        best = None
        for n in (1, 2):
            for formula in combinations_with_replacement(universe(n, n), m):
                counts = Counter(l for c in formula for l in c)
                if any(not counts[x] or not counts[-x] or counts[x]+counts[-x] < 3 for x in range(1, n+1)):
                    continue
                rows = tuple((tuple(sorted(c)), 1) for c in formula)
                key = (sum(map(len, formula)), n, rows)
                if best and best[0] <= key:
                    continue
                trial = frontier(cfg, tree, rows)
                if trial is None:
                    continue
                calls, path = trial
                cost = sum(q**-d for d in calls)
                claim = "one frontier before the next recursive normalization"
                if cfg["measure"] == TRIPLES:
                    a = Fraction(cfg["domain"]["discount"])
                    cost = sum(q**-e["drop"]*a**e["change"] for e in path if e["event"] == "normalized-call")
                    claim = "one frontier after normalizing every child"
                if cost > 1:
                    best = key, dict(cost=str(cost), input=rows, drops=calls, path=path,
                                     minimized_over="canonical normalized unit-weight multisets, n <= 2 and m <= 6",
                                     claim=claim)
        if best:
            return best[1]


def save_violation(out, cfg, tree, report):
    violation = report.get("violation")
    if (violation is None and report["maximum"] is not None and Fraction(report["maximum"]) > 1
            and cfg["domain"]["kind"] in ("symbolic", "template") and report["optimization"] != "interrupted"):
        violation = small_violation(cfg, tree)
    sample, trace = out/"violation.wcnf", out/"violation-trace.json"
    if violation:
        body = wcnf(violation["input"]).encode()
        violation.update(candidate_sha256=report["candidate_sha256"], wcnf_sha256=sha256(body).hexdigest())
        publish(sample, body)
        save(trace, violation)
        report["violation"] = violation
    elif trace.is_file() and sample.is_file():
        # A resumed search can succeed after a previous violation. Only
        # remove our own matching pair, never a hand-edited input.
        try:
            previous = read_json(trace.read_bytes())
        except ValueError:
            return
        if (type(previous) is dict and "candidate_sha256" in previous and
                previous.get("wcnf_sha256") == sha256(sample.read_bytes()).hexdigest()):
            trace.unlink()
            sample.unlink()
