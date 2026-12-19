"""Attainment of a supporting plane by concrete Priority executions.

The usual cleanup lemma permits different choices. For a lower bound on
the submitted policy we must also verify the choices made by its interpreter.
The optional witnesses use only unit weights, no duplicate mergers, and
no autarkies. This small sublanguage suffices to realize the entire plane.
"""
from collections import Counter

from synthesis.language import encode, fields, require
from verifier.formula import is_literal
from .priority import cleanup, control_choice, features, test_on, transitions
from .short import supporting_interval
from .trials import available


def ordered_cleanup(raw, trace, first=()):
    # Check every penalty, rewrite and final injection as in any v2 trace.
    # Independently determine the ordered result, including forced initial
    # eliminations and the least eligible variable after unit cancellation.
    require(all(w == 1 for _, w in raw), "expected a unit-weight witness")
    paid, actual = cleanup(raw, trace)
    clauses = [tuple(sorted(set(c))) for c, _ in raw if c and set(c).isdisjoint(-x for x in c)]
    preferred = iter(map(abs, first))
    while True:
        counts = Counter(l for c in clauses for l in c)
        pivot = next(preferred, None)
        if pivot is None:
            require(len(set(clauses)) == len(clauses), "duplicate in ordered support witness")
            units = {c[0] for c in clauses if len(c) == 1}
            pair = {v for v in units if -v in units}
            if pair:
                clauses = [c for c in clauses if len(c) != 1 or c[0] not in pair]
                continue
            pivot = min((abs(l) for l in counts if not counts[-l] or counts[l]+counts[-l] == 2),
                        default=None)
            if pivot is None:
                break
        if counts[pivot]*counts[-pivot] > 1:
            continue
        block = [c for c in clauses if pivot in c or -pivot in c]
        clauses = [c for c in clauses if pivot not in c and -pivot not in c]
        if counts[pivot] and counts[-pivot]:
            joined = {l for c in block for l in c if abs(l) != pivot}
            if joined and joined.isdisjoint(-l for l in joined):
                clauses.append(tuple(sorted(joined)))
    # A saturating injection in this ordered residual proves that a Hall
    # reduction would not be applied here.
    require(actual == [(c, 1) for c in clauses], "not the result of ordered Priority cleanup")
    return paid, tuple(actual)


def preferred(rows, family, x, order):
    if family == "cubic-branch":
        def neighbours(lit):
            return [next(y for y in c if y != lit) for c, _ in rows if lit in c and len(c) > 1]
        return neighbours(x), neighbours(-x)
    if family == "singleton-branch":
        degree = Counter(abs(l) for c, _ in rows for l in c)
        contacts = Counter(abs(l) for c, _ in rows if x in c for l in c if degree[abs(l)] == 3)
        y = min(contacts, key=lambda v: (order.index(contacts[v]), v))
        return [y], [y]
    return [], []


def fallback(rows, tree, trial):
    """Establish rejection before any coefficient-dependent mass guard."""
    rule = tree["extension"]
    while rule["kind"] == "test":
        rule = rule["yes" if test_on(rows, rule["test"]) else "no"]
    action = rule.get("program")
    if action is None or not available(rows, action):
        require(trial is None, "spurious support trial")
        return "fallback" if action is None else "inapplicable "+action["op"]
    require(action["op"] == "assign-both" and "then" in action and trial is not None,
            "support branch depends on the price guard")
    _, raw = next(transitions(rows, action))
    _, child = ordered_cleanup(raw, trial)
    require(not child and not available(child, action["then"]), "applicable support continuation")
    return "empty residual before second step"


def replay(tree, point, supporting_rows):
    witnesses = tree["attainment"]
    require(supporting_rows and type(witnesses) is dict and witnesses.keys() == supporting_rows.keys(),
            "missing or unexpected attained constraint")
    actual, instances = {}, {}
    for name, entry in witnesses.items():
        fields(entry, ["source", "cleanup", "trial", "branch", "steps", "effects", "penalties"])
        source = entry["source"]
        require(type(source) is list and all(type(c) is list and c and type(w) is int and w == 1 and
                all(is_literal(v) and abs(v) < 2**31 for v in c) for c, w in source),
                "expected a concrete unit-weight formula")
        _, rows = ordered_cleanup(source, entry["cleanup"])
        require(encode(source) == encode(rows), "support input must already be normalized")
        reason = fallback(rows, tree, entry["trial"])
        family, x = control_choice(rows, tree["order"])
        require(name.startswith(family+"/") and encode(entry["branch"]) == encode([[x], [-x]]),
                "wrong attained split")
        before, changes, penalties = features(rows, len(point)), [], []
        require(type(entry["steps"]) is list and len(entry["steps"]) == 2, "wrong support arity")
        for lit, trace, first in zip((x, -x), entry["steps"], preferred(rows, family, x, tree["order"])):
            raw = [(tuple(v for v in c if v != -lit), w) for c, w in rows if lit not in c]
            paid, child = ordered_cleanup(raw, trace, first)
            require(len(child) < len(rows), "nondecreasing attained call")
            penalties.append(paid)
            changes.append([a-b for a, b in zip(features(child, len(point)), before)])
        require(encode(penalties) == encode(entry["penalties"]), "wrong attained offset")
        require(encode(entry["effects"]) == encode(changes) == encode(supporting_rows[name]),
                "support bound not attained")
        actual[name] = changes
        instances[name] = dict(clauses=len(rows), variables=len({abs(v) for c, _ in rows for v in c}),
                               pivot=x, guard=reason, effects=changes, penalties=penalties)
    # Recompute the exact gradient from the concrete effects alone.
    tangent = supporting_interval(tree["short"]["support"], point, actual)
    return dict(scope="one-step mass inequalities of the submitted policy only",
                lower=tangent["lower"], instances=instances)
