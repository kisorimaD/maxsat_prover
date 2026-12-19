"""Learn open identities on demand and iterate them under an exact measure.

A run is a linear instance of the same proof tree used for branching.
Library lookup is tried again at every step. If no cheaper composition
is found, the current residual supplies new, occurrence-closed patterns.
"""

from collections import Counter

from verifier.vcsp.steps import canonical, state_id

from .core import INF, integer, require
from .counts import Scores
from .discover import discover
from .embedding import instantiate
from .library import bundle, compose, present, profile, unpack
from .reduce import apply


def rewrite(f, point, *, library=None, learn=True, slots=4, depth=2, limit=500, rounds=32, fixed=False):
    """The bound on discovery is separate from exhaustive absence queries."""
    entries = [] if library is None else list(unpack(library))
    require(learn or entries, "provide a library or enable learning")
    require(all(profile(e) == f.profile for e in entries), "incompatible library")
    require(
        all("rule" not in e or len(e["rule"]["actions"]) == 1 for e in entries),
        "use compose for branching programs",
    )
    integer(rounds, 1, 200)
    integer(depth, 1, 4)
    integer(limit, 1)
    integer(slots, 1, 10)
    keys = {canonical([e["rule"], e["tests"], e["outside"]]) for e in entries if "rule" in e}
    known = {e["id"]: e for e in entries}
    scores = Scores(f, entries, point)
    root = cursor = {}
    state = f
    stats = Counter()
    history = []

    def learn_here():
        doc, report = discover(state, slots=slots, fixed=fixed, depth=depth, limit=limit)
        stats["searches"] += 1
        stats["examined"] += report["examined"]
        stats["truncated"] += int(report["truncated"])
        old = len(entries)
        for e in doc["entries"]:
            key = canonical([e["rule"], e["tests"], e["outside"]])
            if key in keys:
                continue
            keys.add(key)
            i = len(entries) + 1
            while "learned-" + str(i) in known:
                i += 1
            e["id"] = "learned-" + str(i)
            entries.append(e)
            known[e["id"]] = e
        stats["new"] += len(entries) - old
        return len(entries) > old

    def choose():
        if not entries:
            return None
        doc, report = compose(state, bundle(entries), point, depth=depth, limit=limit)
        stats["bindings"] += report["explored"]
        stats["truncated"] += int(report["truncated"])
        return doc["tree"] if "use" in doc["tree"] else None

    for _ in range(rounds):
        if not state.factors or state.offset == INF:
            break
        plan = choose()
        if plan is None and learn and learn_here():
            plan = choose()
        if plan is None:
            break
        before = state
        used = []
        while "use" in plan:
            item = known[plan["use"]]
            match = plan["match"]
            child = {}
            cursor.update(
                state=state_id(state), use=item["id"], match=match, children=[child], **scores.evidence(state)
            )
            cursor = child
            if "window" in item:
                state = apply(state, match)
            else:
                rule = item["rule"]
                state = instantiate(state, rule["pattern"], rule["actions"][0], match, item["outside"])
            used.append(item["id"])
            (plan,) = plan["children"]
        price = scores.price(before, state)
        require(price < 1, "nonimproving segment")
        history.append(dict(rules=used, price=str(price)))
    if not entries:
        reason = "budget exhausted" if stats["truncated"] else "no identity in the inspected grammar"
        return bundle([], [dict(reason=reason)]), dict(history=history, **stats)
    # This claim concerns left sides and their outside literals only. An
    # expensive action or an unvisited search candidate is never 'absent'.
    absent = [e["id"] for e in entries if not present(e, state)]
    cursor.update(
        state=state_id(state), leaf=True, residual=state.data(), absent=absent, **scores.evidence(state)
    )
    doc = dict(format="vcsp-composition-1", library=bundle(entries), input=f.data(), point=point, tree=root)
    return doc, dict(history=history, absent=absent, **stats)
