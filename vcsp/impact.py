"""Synthesize structural consequences of local edits at arbitrary boundaries."""

from itertools import combinations

from verifier.vcsp.impact import embedding, inference, parameters, surfaces

from .core import INF, Factor, Formula
from .counts import disjoint
from .embedding import matches
from .library import bundle, unpack
from .pattern import new_names


def proposals(p, slots, closed, spec):
    if "window" in spec:
        lo, hi = spec["window"]["roles"]
        for k in range(lo, min(len(closed), hi) + 1):
            for roles in combinations(sorted(closed), k):
                positions = [i for i, r in enumerate(slots) if set(roles).intersection(map(abs, r.head))]
                yield dict(roles=list(roles), positions=positions)
        return
    if spec["outside"]:
        return
    # Match the required heads first, postponing the universal tests on
    # the unexplored remainders to the proof kernel.
    eligible = [i for i, r in enumerate(slots) if r.certain]
    hard = p["profile"] == "minones"
    t = spec["pattern"]
    if not t["private"] and len(t["rows"]) == 1 and len(t["rows"][0][1]) <= 1:
        # A one-slot counter needs just one witness per position. A
        # public role can take either sign except under a unary charge.
        op, head, _ = t["rows"][0]
        for i in eligible:
            row = slots[i]
            if row.op != op:
                continue
            if not head:
                yield dict(roles=[], positions=[i])
                continue
            sign = 1 if head[0] > 0 else -1
            value = next((x * sign for x in row.head if not hard or x * sign > 0), None)
            if value is not None:
                yield dict(roles=[value], positions=[i])
        return
    frame = Formula(
        p["profile"], tuple(Factor(slots[i].op, slots[i].head, INF if hard else 1) for i in eligible)
    )
    rows = [[op, args, str(i)] for i, (op, args, _) in enumerate(t["rows"])]
    exposed = dict(t, rows=rows, tails={r[2]: [0, None] for r in rows}, weights="hard" if hard else "*")
    for hit in matches(frame, exposed):
        yield dict(hit, positions=[eligible[i] for i in hit["positions"]])


def guaranteed(p, slots, closed, spec):
    by_support = {}
    for hit in proposals(p, slots, closed, spec):
        key = tuple(sorted(hit["positions"]))
        if key in by_support:
            continue
        try:
            embedding(p, slots, closed, spec, hit)
        except ValueError:
            continue
        by_support[key] = hit
    rows = sorted(by_support)
    # This is a lower bound. Unlike a concrete recount, completeness of
    # this witness search is neither assumed nor required.
    chosen = range(len(rows)) if all(len(x) == 1 for x in rows) else disjoint(rows, 32)
    return [by_support[rows[i]] for i in chosen]


def evidence(item, index, subjects):
    if "window" in item:
        return {key: dict(old=[], new=[]) for key in subjects}
    p = item["rule"]["pattern"]
    a = item["rule"]["actions"][index]
    old, new, _, _ = surfaces(p, a)
    closed = set(p["private"])
    return {
        key: dict(
            old=guaranteed(p, old, closed, spec), new=guaranteed(p, new, closed | new_names(p, a), spec)
        )
        for key, (spec, _, _) in subjects.items()
    }


def certificate(doc, point):
    doc = bundle(unpack(doc))
    _, items, subjects, prices = parameters(doc, point)
    steps = []
    for item in items:
        arms = []
        for i in range(len(item["rule"]["actions"]) if "rule" in item else 1):
            proof = evidence(item, i, subjects)
            arms.append(dict(packing=proof, claim=inference(item, i, subjects, prices, proof)))
        steps.append(dict(id=item["id"], arms=arms))
    return dict(format="vcsp-impact-1", library=doc, point=point, steps=steps)
