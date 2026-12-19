"""Joint search for a pin cover, counted output shapes and rational prices.

Only the winning implication is exported. All admissibility, coverage and
cost claims in it must pass replay without this search module.
"""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from verifier.vcsp.impact import charge, inference, lower, surfaces
from verifier.vcsp.steps import canonical

from .core import fields, integer, rational, require
from .impact import certificate, evidence
from .library import bundle, entry
from .local import candidates, cover, obligations
from .pattern import RULE, template, validate


def observations(p, options):
    """Abstract guaranteed output gates by type, one literal and width.

    One gate gives at most one support per position, so these counts are
    bounded by m, even when the same literal has unbounded degree.
    """
    seen = set()
    for act in options:
        _, out, _, _ = surfaces(p, act)
        for slot in out:
            if not slot.certain:
                continue
            signs = {1 if x > 0 or p["profile"] != "minones" else -1 for x in slot.head}
            for sign in sorted(signs or {0}):
                head = [sign] if sign else []
                a = slot.low - len(head)
                b = None if slot.high is None else slot.high - len(head)
                tag = "tail" if b != 0 else None
                shape = template(
                    p["profile"], [[slot.op, head, tag]], [], widths={tag: [a, b]} if tag else {}
                )
                key = canonical(shape)
                if key not in seen:
                    seen.add(key)
                    yield shape


def points(q, features, maximum, grid):
    # At most m copies of each generated feature. Restrict prices U to
    # q * product(U) >= 1. This also pays for simultaneous exterior losses.
    values = [1 / q + i * (1 - 1 / q) / grid for i in range(grid)]
    for size in range(1 + min(len(features), maximum)):
        for chosen in combinations(features, size):
            for bases in product(values, repeat=size):
                if q * prod(bases) >= 1:
                    yield dict(zip(chosen, bases))


def choose(needs, arms, prices):
    # Exclude an unproved alternative *before* asking the cover worker.
    costs = []
    indices = []
    for i, arm in enumerate(arms):
        active = {k: b for k, b in arm["bounds"].items() if k in prices}
        effect = charge(prices, arm["m"], arm["k"], active)
        if "price" in effect:
            indices.append(i)
            costs.append(Fraction(effect["price"]))
    obligations = [sum(1 << j for j, k in enumerate(indices) if mask >> k & 1) for mask in needs]
    if not all(obligations):
        return None
    ids = cover(obligations, costs)
    return sum(costs[j] for j in ids), [indices[j] for j in ids]


def tune(cfg, *, maximum=2, grid=8, cap=4, tests=(), depth=0, limit=500):
    fields(cfg, "pattern", "grammar", "mark", "q")
    p, grammar = cfg["pattern"], cfg["grammar"]
    validate(p)
    q = rational(cfg["q"])
    require(q > 1, "expected q > 1")
    integer(maximum, 0, 2)
    integer(grid, 1, 32)
    integer(cap, 1, 32)
    integer(depth, 0, 12)
    integer(limit, 1)
    key = "k" if p["profile"] == "minones" else "m"
    options = list(candidates(p, grammar))
    needs, missing = obligations(p, options)
    if missing is not None or not needs:
        reason = missing or "no feasible rows"
        return bundle([], [dict(reason=reason)]), dict(candidates=len(options), open=reason)

    # Preparation only. No unselected action is assumed to form an
    # identity. Proof of the final cover runs after selection.
    def local(selected, paths=()):
        rule = dict(format=RULE, pattern=p, actions=selected)
        return entry("cover", rule, grammar["outside"], tests, origin="synthesized", derivation=paths)

    paths = []
    if depth:
        from .refine import expand

        options, paths, needs, refinement = expand(p, options, needs, depth, limit)
    candidate = local(options)
    observed = {f"shape-{i}": shape for i, shape in enumerate(observations(p, options), 1)} if maximum else {}
    # Budget k need not bound m. A fixed cap leaves a constant at the base.
    bound = cap if key == "k" else None
    subjects = {k: (dict(pattern=t, outside=[]), "supports", bound) for k, t in observed.items()}
    neutral = {key: q, **{k: Fraction(1) for k in observed}}
    arms = [
        inference(candidate, i, subjects, neutral, evidence(candidate, i, subjects))
        for i in range(len(options))
    ]
    # A discount with nonpositive gain in every alternative cannot make
    # a single arm cheaper at any additional exterior drop.
    useful = [k for k in subjects if any((lower(a["bounds"][k], 0) or 0) > 0 for a in arms)]
    best = None
    changes = []
    report = dict(
        candidates=len(options),
        shapes=observed,
        eligible=useful,
        obligations=len(needs),
        parameter=key,
        grid=grid,
        max_features=maximum,
        tried=0,
        open_points=0,
        improvements=changes,
    )
    if paths:
        report["refinement"] = refinement
    for extra in points(q, useful, maximum, grid):
        report["tried"] += 1
        assessed = choose(needs, arms, {key: q, **extra})
        if assessed is None:
            report["open_points"] += 1
            continue
        value, ids = assessed
        if best is None or value < best[0]:
            best = value, ids, extra
            changes.append(dict(price=str(value), chosen=ids, bases={k: str(v) for k, v in extra.items()}))
    require(best is not None, "failed to price even the scalar measure")
    _, ids, prices = best
    items = [dict(id=k, pattern=observed[k], outside=[], origin="synthesized") for k in prices]
    chosen = [paths[i] for i in ids] if paths else []
    if chosen:
        refinement["edits"] = [len(path) - 1 for path in chosen]
    items.append(local([options[i] for i in ids], chosen))
    point = {key: str(q)}
    for k, v in prices.items():
        point[k] = dict(of=k, mode="supports", base=str(v))
        if bound is not None:
            point[k]["cap"] = bound
    return certificate(bundle(items), point), report
