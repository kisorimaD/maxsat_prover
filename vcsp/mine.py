"""Generalize checked executions into new independently valid local rules.

An execution suggests which names to expose. Its chosen pivot, operations,
numeric weights, exterior and claimed savings do not enter the proof.
"""

from verifier.vcsp.dispatch import verify

from .core import Formula, integer, rational, require
from .discover import extract
from .impact import certificate
from .library import bundle
from .pattern import names
from .tune import tune


def used_names(doc):
    """Trace pins, private roles and projections back to candidate root names."""
    if doc["format"] == "vcsp-patches-1":
        return {abs(x) for x in doc["pins"]} | {v for step in doc["steps"] for v in step["private"]}
    items = {e["id"]: e for e in doc["library"]["entries"]}
    selected = set()
    queue = [doc["tree"]]
    while queue:
        node = queue.pop()
        if "leaf" in node:
            continue
        queue.extend(node["children"])
        hit = node["match"]
        item = items[node["use"]]
        if "window" in item:
            selected.update(hit["private"])
            continue
        rule = item["rule"]
        p = rule["pattern"]
        role = dict(zip(sorted(names(p)), hit["roles"], strict=True))
        exposed = set(p["private"]) | {abs(lit) for a in rule["actions"] for lit in a["pin"]}
        selected.update(abs(role[x]) for x in exposed)
    return selected


def sources(doc):
    kind = doc["format"]
    require(
        kind in ("vcsp-attainment-1", "vcsp-composition-1", "vcsp-patches-1"),
        "expected concrete executions with a root input",
    )
    require(verify(doc)["status"] == "verified", "unverified source")
    if kind == "vcsp-attainment-1":
        for sample in doc["samples"]:
            used = {abs(sample["pivot"])}
            used.update(v for arm in sample["arms"] for step in arm["steps"] for v in step["private"])
            yield Formula.parse(sample["input"]), sorted(used)
    else:
        f = Formula.parse(doc["input"])
        # A descendant may use fresh selectors. Even a coincident index
        # can only propose an extra role: extract checks all real positions.
        yield f, sorted(used_names(doc) & f.variables)


def mine(doc, *, q=None, depth=2, limit=2000):
    sources_found = list(sources(doc))
    profile = sources_found[0][0].profile
    axis = "k" if profile == "minones" else "m"
    point = doc["proof"]["policy"]["point"] if "proof" in doc else doc["point"]
    if q is None:
        require(axis in point, f"source has no price for {axis}, set --q")
        q = point[axis]
    q = rational(q)
    require(q > 1, "set --q to a scalar base greater than one")
    integer(depth, 0, 12)
    integer(limit, 1)
    entries, attempts = [], []
    for i, (f, used) in enumerate(sources_found, 1):
        info = dict(index=i, private=used)
        attempts.append(info)
        try:
            p, match = extract(f, used)
        except ValueError as exc:
            info["open"] = str(exc)
            continue
        info["positions"] = match["positions"]
        # The same grammar on all profiles. Rechoose the pins and their
        # continuations, comparing all proposals at one scalar price.
        pins = [lit for x in sorted(names(p)) for lit in (x, -x)]
        cfg = dict(pattern=p, q=str(q), mark=1, grammar=dict(literals=pins, max_pins=1, add=[], outside=[]))
        result, search = tune(cfg, maximum=0, depth=depth, limit=limit)
        info["search"] = search
        if result["format"] != "vcsp-impact-1":
            info["open"] = result["open"]
            continue
        (entry,) = result["library"]["entries"]
        entry["id"] = f"trace-{i}"
        entries.append(entry)
        info["rule"] = entry["id"]
    measure = {axis: str(q)}
    report = dict(source=doc["format"], point=measure, attempts=attempts)
    if not entries:
        return bundle([], [dict(reason=info["open"]) for info in attempts]), report
    return certificate(bundle(entries), measure), report
