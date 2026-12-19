"""Replay a support bound, independent of concrete strategy identifiers."""

from functools import lru_cache
from itertools import combinations

from vcsp.core import Formula, fields, integer, literals, require
from vcsp.pattern import names

from .local import verify
from .predicates import applicable, validate_query
from .steps import canonical, supports, validate_probe


@lru_cache(None)
def packing(size, degree=3, limit=4):
    """Maximal family of equal-size supports, up to the injection cap.

    Exhaustive clique search is small at <=7 positions. Coincident
    supports are allowed whenever even their union passes the test.
    """
    if size < degree:
        return 0
    if limit < degree:
        return size
    choices = [frozenset(c) for c in combinations(range(size), degree)]
    edges = [
        sum(1 << j for j in range(i + 1, len(choices)) if len(a | choices[j]) > limit)
        for i, a in enumerate(choices)
    ]
    best = 0

    def visit(available, count):
        nonlocal best
        best = max(best, count)
        while count + available.bit_count() > best and best < size:
            first = available & -available
            available -= first
            visit(available & edges[first.bit_length() - 1], count + 1)

    visit((1 << len(choices)) - 1, 0)
    return best


def routing(rule, mode, part):
    """Check that the union contributed by every group has at most
    r*(group size - 1) missing labels at its output. Opaque tail labels
    pass unchanged, and can only reduce the difference on explicit heads.
    """
    fields(part, "groups", "retired", "rate", *(["paid"] if "paid" in part else []))
    rate = integer(part["rate"])
    paid = set(literals(part.get("paid", [])))
    require(canonical(sorted(paid)) == canonical(part.get("paid", [])), "repeated or unordered charge")
    losses = set()
    p = rule["pattern"]
    require(p.get("weights") != "layer", "unaccounted residual weight")
    (a,) = rule["actions"]
    require(not a["pin"], "fixations need a new parent")
    before = p["rows"]
    outgoing = [(before[i][1], [i]) for i in a["keep"]]
    outgoing.extend((h, ids) for _, h, ids in a["emit"])
    outgoing.sort(key=lambda t: t[1])
    require(type(part["groups"]) is list and len(outgoing) == len(part["groups"]), "missing group")
    unassigned = set(range(len(before)))
    for (head, ids), data in zip(outgoing, part["groups"], strict=True):
        fields(data, "source", "lost")
        require(
            ids and set(ids) <= unassigned and canonical(ids) == canonical(data["source"]),
            "missing or repeated origin",
        )
        unassigned.difference_update(ids)

        def label(x):
            return x if mode == "literal" else abs(x)

        src = {label(v) for i in ids for v in before[i][1]}
        dst = {label(v) for v in head}
        require(all(abs(x) not in names(p) for x in dst - src), "copied label in transported block")
        lost = sorted(src - dst)
        losses.update(lost)
        require(
            canonical(data["lost"]) == canonical(lost) and len(set(lost) - paid) <= rate * (len(ids) - 1),
            "unfunded loss",
        )
    require(paid <= losses, "unrelated loss charged")
    require(canonical(sorted(unassigned)) == canonical(part["retired"]), "wrong retirement")
    return rate


def replay(doc):
    fields(
        doc,
        "format",
        "rules",
        "parts",
        "probe",
        "degree",
        "distinct",
        "guards",
        "sample",
        "full",
        "live_rate",
        *(["step_rate"] if "step_rate" in doc else []),
        "tail_rate",
        "open",
    )
    require(doc["format"] == "vcsp-transport-1" and doc["distinct"] is True, "missing injection premise")
    validate_probe(doc["probe"])
    mode, lo, hi = doc["probe"]
    require((lo, hi) == (1, None), "width-filtered token changes require a separate check")
    degree = integer(doc["degree"], 1, 8)
    rules = doc["rules"]
    require(
        type(rules) is list and rules and type(doc["parts"]) is list and len(doc["parts"]) == len(rules),
        "incomplete step family",
    )
    profiles = set()
    for rule in rules:
        verify(rule)
        profiles.add(rule["pattern"]["profile"])
    require(len(profiles) == 1, "different profiles in one segment")
    require(type(doc["guards"]) is list and len(doc["guards"]) <= 1, "unexpected premises")
    pair_limit = -1
    for guard in doc["guards"]:
        validate_query(guard)
        require(
            guard["probe"] == doc["probe"] and not guard["exists"] and guard["arity"] == 2,
            "invalid exclusion",
        )
        pair_limit = guard["limit"]
    require(type(doc["full"]) is list and 1 <= len(doc["full"]) <= 8, "invalid support range")
    for e, hi in enumerate(doc["full"]):
        require(packing(e, degree, pair_limit) <= integer(hi, 0, e), "retired support bound too small")
    missing = [i for i, p in enumerate(doc["parts"]) if p is None]
    require(
        type(doc["open"]) is list and [integer(case["index"]) for case in doc["open"]] == missing,
        "missing proof obligation",
    )
    r = integer(doc["live_rate"])
    extra = integer(doc.get("step_rate", 0))
    for rule, part in zip(rules, doc["parts"], strict=True):
        if part is not None:
            require(routing(rule, mode, part) <= r, "unpaid local charge")
            drop = len(rule["pattern"]["rows"]) - len(part["groups"])
            require(len(part.get("paid", [])) <= extra * drop, "unpaid exception")
    # Live losses can be paid per group or once per whole step. The
    # latter bound telescopes even when a group is retired later.
    require(integer(doc["tail_rate"], 1) >= max(1, r) + extra, "uncovered tail of possible decreases")
    if doc["sample"] is not None:
        fields(doc["sample"], "formula", "positions")
        f = Formula.parse(doc["sample"]["formula"])
        require(f.profile in profiles, "sample has another profile")
        require(applicable(dict(tests=doc["guards"]), f), "sample contradicts guard")
        pos = doc["sample"]["positions"]
        items = supports(f, doc["probe"])
        require(
            type(pos) is list
            and len(pos) == len(set(pos)) == len(items)
            and all(integer(i) in items[x] for x, i in zip(sorted(items), pos, strict=True)),
            "sample violates injection",
        )
    return dict(
        status="incomplete" if missing else "verified",
        scope="implication",
        profile=profiles.pop(),
        steps=len(rules),
        probe=doc["probe"],
        degree=degree,
        full=doc["full"],
        live_rate=r,
        step_rate=extra,
        tail_rate=doc["tail_rate"],
        sample=doc["sample"] is not None,
        requires=dict(distinct_positions=True, absence=doc["guards"]),
        open=doc["open"],
    )
