"""Verify frame-preserving patches and transport of local support.

No operation labels. A patch provides indices, costs and output factors.
The semantic and incidence proofs are independent: a valid subproblem
replacement need not permit origin accounting.
"""

import json
from hashlib import sha256
from itertools import combinations

from vcsp.core import (
    INF,
    Factor,
    Formula,
    assignments,
    fields,
    integer,
    literals,
    price,
    rational,
    require,
    total,
)
from vcsp.measure import delta, rank, ratio


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def state_id(f):
    return sha256(canonical(f.data()).encode()).hexdigest()


def variables(rows):
    return {abs(x) for r in rows for x in r.args}


def boundary_samples(rows, public):
    """One explicit assignment per attainable joint truth signature.

    The checker retains a representative, not the generator's counts,
    intersection masks, estimated widths or chosen subcube.
    """
    if any(f.op == "table" for f in rows):
        require(len(public) <= 16, "table interface too large")
        yield from assignments(sorted(public))
        return
    require(len(rows) <= 14, "too many incident factors")
    reachable = {frozenset(): set()}
    hits = {}
    for i, row in enumerate(rows):
        for x in row.args:
            hits.setdefault(x if row.op == "or" else -x, set()).add(i)
    for x in sorted(public):
        next_rows = {}
        for signature, values in reachable.items():
            for lit in (-x, x):
                key = signature.union(hits.get(lit, ()))
                next_rows.setdefault(key, values | {x} if lit > 0 else values)
        reachable = next_rows
    yield from reachable.values()


def check_patch(f, step, *, tables=0, selectors=0):
    fields(step, "take", "put", "private", "constant", "witness")
    indices, hidden = step["take"], step["private"]
    require(
        type(indices) is list
        and indices
        and all(integer(i, 0, len(f.factors) - 1) >= 0 for i in indices)
        and indices == sorted(set(indices)),
        "stale or repeated positions",
    )
    require(
        type(hidden) is list and all(integer(x, 1) for x in hidden) and hidden == sorted(set(hidden)),
        "bad private set",
    )
    require(type(step["put"]) is list, "bad output list")
    src = [f.factors[i] for i in indices]
    frame = [row for i, row in enumerate(f.factors) if i not in indices]
    out = [Factor(*item) for item in step["put"]]
    charge = price(step["constant"])
    space = variables(src)
    public = space - set(hidden)
    require(
        set(hidden) <= space and not variables(frame).intersection(hidden),
        "private variable also used in frame",
    )
    fresh = variables(out) - public
    require(len(fresh) <= selectors and fresh.isdisjoint(f.variables), "unjustified output variable")
    for row in out:
        if row.op == "table":
            require(tables and len(row.args) <= tables, "output table not authorized")
        elif f.profile == "minones":
            require(row.op == "or" and row.cost == INF and len(row.args) <= 3, "invalid Min-Ones output")
        else:
            require((f.profile == "signed" or row.op == "or") and row.cost != INF, "outside gate language")
    if step["witness"] is not None:
        # Simple zero-cost witness, also for large blocks where exhaustive
        # truth expansion is unhelpful. Remaining public values are free.
        pins = literals(step["witness"])
        require(
            len(set(map(abs, pins))) == len(pins) and set(map(abs, pins)) <= set(hidden),
            "witness touches the frame",
        )
        require(
            charge == 0 and not out and (f.profile != "minones" or all(x < 0 for x in pins)),
            "witness has a cost",
        )
        require(
            all(c.op != "table" and c.restrict(set(pins)) == (0, None) for c in src),
            "witness fails to settle all gates",
        )
    else:
        require(len(hidden) <= 10, "too many internal names")
        for b in boundary_samples(src + out, public):
            lhs = min(
                total([len(x) if f.profile == "minones" else 0] + [g.at(x | b) for g in src])
                for x in assignments(hidden)
            )
            rhs = min(
                total([charge, len(new) if f.profile == "minones" else 0] + [g.at(b | new) for g in out])
                for new in assignments(sorted(fresh))
            )
            require(lhs == rhs, f"patch changes optimum at {sorted(b)}")
    child = Formula(f.profile, tuple(frame + out), total((f.offset, charge)), f.ceiling)
    require(rank(child) < rank(f), "nondecreasing simplification rank")
    return child


def labels(row, probe, skip):
    mode, lo, hi = probe
    if len(row.args) < lo or (hi is not None and len(row.args) > hi):
        return set()
    return {abs(v) if mode == "variable" else v for v in row.args if abs(v) not in skip}


def supports(f, probe, skip=()):
    result = {}
    for i, c in enumerate(f.factors):
        for v in labels(c, probe, skip):
            result.setdefault(v, set()).add(i)
    return result


def validate_probe(probe):
    require(type(probe) is list, "expected an incidence probe")
    mode, lo, hi = probe
    require(mode in ("variable", "literal"), "unknown incidence feature")
    integer(lo)
    if hi is not None:
        integer(hi, lo)


def check_premises(f, data):
    fields(data, "state", "probe", "injection", "absence", "rate", "effect")
    require(data["state"] == state_id(f), "fact belongs to another state")
    validate_probe(data["probe"])
    items = supports(f, data["probe"])
    witness = data["injection"]
    require(
        type(witness) is list
        and len(witness) == len(items) == len(set(witness))
        and all(type(pos) is int and pos in items[x] for x, pos in zip(sorted(items), witness)),
        "no injective allocation of original slots",
    )
    require(type(data["absence"]) is list, "missing observation list")
    for k, threshold in data["absence"]:
        integer(k, 1, 3)
        integer(threshold, 0, len(f.factors))
        require(
            all(len(set().union(*subset)) > threshold for subset in combinations(items.values(), k)),
            "counterexample to negative observation",
        )
    integer(data["rate"])


def check_flow(states, pins, steps, data):
    """Induct on patches. Each live group G carries at most r*(|G|-1)
    missing labels. A deletion retires its complete origin set.
    """
    parent = states[0]
    check_premises(parent, data)
    probe, rate = data["probe"], data["rate"]
    skip = set(map(abs, pins))
    labels_of = lambda c: labels(c, probe, skip)
    origins = []
    gone = set()
    for i, c in enumerate(parent.factors):
        _, after = c.restrict(set(pins))
        if after is None:
            gone.add(i)
        else:
            require(labels_of(c) <= labels_of(after), "unpaid loss during pinning")
            origins.append({i})
    s = len(gone)
    for f, g, patch in zip(states[1:], states[2:], steps):
        ids = patch["take"]
        require(len(patch["put"]) <= 1, "origin split has no transfer proof")
        union = set().union(*(origins[i] for i in ids))
        origins = [group for i, group in enumerate(origins) if i not in ids]
        if not patch["put"]:
            gone.update(union)
        else:
            after = labels_of(g.factors[-1])
            before = set().union(*(labels_of(f.factors[i]) for i in ids))
            require(len(before - after) <= rate * (len(ids) - 1), "step exceeds disappearance budget")
            origins.append(union)
            required = set().union(*(labels_of(parent.factors[i]) for i in union))
            require(len(required - after) <= rate * (len(union) - 1), "invalid accumulated loss")
    d = len(parent.factors) - len(states[-1].factors)
    require(
        len(gone) + sum(len(g) - 1 for g in origins) == d and len(origins) == len(states[-1].factors),
        "origin balance violated",
    )
    # Independent negative observations give bounds on how many labels
    # can be contained in any e retired positions.
    rows = []
    for e in range(s, d + 1):
        inside = min([e] + [k - 1 for k, limit in data["absence"] if e <= limit])
        rows.append([e, inside, rate * (d - e)])
    bound = max(a + b for _, a, b in rows)
    missing = set(supports(parent, probe, skip)) - set(supports(states[-1], probe, skip))
    require(len(missing) <= bound, "lost more labels than allowed")
    expected = dict(
        decrease=d,
        immediate=s,
        retired=sorted(gone),
        origins=list(map(sorted, origins)),
        cases=rows,
        bound=bound,
        missing=sorted(missing),
    )
    require(canonical(expected) == canonical(data["effect"]), "wrong accounting or missing case")
    return expected


def replay(doc, *, source=None):
    fields(
        doc,
        "format",
        "input",
        "pins",
        "steps",
        "output",
        "point",
        "segments",
        "tables",
        "facts",
        "probes",
        "open",
    )
    require(doc["format"] == "vcsp-patches-1", "unknown patch format")
    root = Formula.parse(doc["input"])
    if source is not None:
        require(root == source, "different source")
    tables = integer(doc["tables"], 0, 12)
    pins = literals(doc["pins"])
    point = doc["point"]
    require(type(point) is dict and point and all(rational(x) > 0 for x in point.values()), "invalid point")
    first = root.restrict(pins)
    states = [root, first]
    require(
        type(doc["steps"]) is list and type(doc["segments"]) is list and type(doc["facts"]) is list,
        "expected lists",
    )
    for patch in doc["steps"]:
        states.append(check_patch(states[-1], patch, tables=tables))
    require(states[-1] == Formula.parse(doc["output"]), "incorrect residual")
    last = 0
    for end in doc["segments"]:
        integer(end, last + 1, len(doc["steps"]))
        require(
            ratio(delta(states[last + 1], states[end + 1], point), point) < 1,
            "segment does not decrease selected mass",
        )
        last = end
    require(last == len(doc["steps"]), "incomplete partition into improving segments")
    require(type(doc["probes"]) is list and type(doc["open"]) is list, "missing proof requirements")
    for probe in doc["probes"]:
        validate_probe(probe)
    for case in doc["open"]:
        fields(case, "probe", "reason")
        require(type(case["reason"]) is str and case["reason"], "missing reason")
    requests = list(map(canonical, doc["probes"]))
    require(
        len(requests) == len(set(requests))
        and sorted(requests) == sorted(canonical(x["probe"]) for x in doc["facts"] + doc["open"]),
        "missing or repeated proof for a requested probe",
    )
    facts = [check_flow(states, pins, doc["steps"], data) for data in doc["facts"]]
    return dict(
        status="incomplete" if doc["open"] else "verified",
        scope="one-instance",
        semantic="verified",
        open=doc["open"],
        steps=len(doc["steps"]),
        effects=facts,
        ratio=str(ratio(delta(first, states[-1], point), point)),
    )
