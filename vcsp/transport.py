"""Infer a bound for unbounded compositions from finite, local rewrites.

The labels of a live position can only be lost at an explicit head
edit. Each incoming position must have at most one outgoing arc.
"""

from functools import lru_cache
from math import comb

from .core import integer, require


@lru_cache(None)
def capacity(size, degree, pair_limit):
    """Upper bound on fully retired labels with the specified support size.

    A pair condition restricts intersection to at most t positions.
    Count incidences through one position and recurse on its link. An
    inclusion-exclusion bound also applies to every subfamily.
    """
    if size < degree:
        return 0
    if pair_limit < degree:
        return size
    overlap = max(-1, 2 * degree - pair_limit - 1)

    def counting(n, k, t):
        if t < 0:
            return 1
        return n * counting(n - 1, k - 1, t - 1) // k

    upper = min(size, counting(size, degree, overlap))
    for k in range(2, upper + 1):
        if degree * k - overlap * comb(k, 2) > size:
            return k - 1
    return upper


def infer(rule, mode, *, charge_once=False):
    """Track carried labels and charge exceptions against a whole edit.

    An old name lost in several output groups can be paid once. This
    also handles a group of one when a different group funds the edit.
    """
    from .discover import raw
    from .pattern import names

    p = rule["pattern"]
    if p["weights"] == "layer":
        return None, "a common layer can leave residual sources"
    if len(rule["actions"]) != 1 or rule["actions"][0]["pin"]:
        return None, "a recursive split or pin starts a new segment"
    seen, groups, paid = set(), [], set()
    for _, head, inputs in raw(p, rule["actions"][0]):
        if not inputs or seen.intersection(inputs):
            return None, "a live position has no origin or an origin was copied"
        seen.update(inputs)
        label = abs if mode == "variable" else int
        before = {label(x) for i in inputs for x in p["rows"][i][1]}
        after = {label(x) for x in head}
        if any(abs(x) in names(p) for x in after - before):
            return None, "an output introduces labels outside its own group"
        loss = before - after
        if len(inputs) == 1 or charge_once:
            paid.update(loss)
        groups.append(dict(source=list(inputs), lost=sorted(loss)))
    if paid and len(groups) == len(p["rows"]):
        return None, "a live edit loses labels without consuming positions"
    rate = 0
    for group in groups:
        loss = len(set(group["lost"]) - paid)
        if loss:
            joins = len(group["source"]) - 1
            rate = max(rate, (loss + joins - 1) // joins)
    return dict(
        groups=groups, retired=sorted(set(range(len(p["rows"]))) - seen), paid=sorted(paid), rate=rate
    ), None


def certificate(rules, *, mode="variable", degree=3, pair_limit=None, cutoff=7, sample=None):
    """An implication about any sequence of the indicated rule shapes.

    The caller must establish the two parent premises. An optional
    concrete sample supplies witnesses for exactly those premises.
    """
    from verifier.vcsp.steps import supports

    from .facts import injection

    require(rules and mode in ("variable", "literal"), "expected a rule family and label mode")
    integer(degree, 1, 8)
    integer(cutoff, 0, 7)
    if pair_limit is not None:
        integer(pair_limit)
    probe = [mode, 1, None]
    guards = [] if pair_limit is None else [dict(probe=probe, arity=2, limit=pair_limit, exists=False)]
    bounds = [capacity(e, degree, -1 if pair_limit is None else pair_limit) for e in range(cutoff + 1)]
    parts, pending = [], []
    for i, rule in enumerate(rules):
        part, reason = infer(rule, mode)
        parts.append(part)
        if reason:
            pending.append(dict(index=i, reason=reason))
    r = max((x["rate"] for x in parts if x), default=0)
    step_rate = 0
    for rule, part in zip(rules, parts, strict=True):
        if part and part["paid"]:
            drop = len(rule["pattern"]["rows"]) - len(part["groups"])
            step_rate = max(step_rate, (len(part["paid"]) + drop - 1) // drop)
    example = None
    if sample is not None:
        example = dict(formula=sample.data(), positions=injection(supports(sample, probe)))
    return dict(
        format="vcsp-transport-1",
        rules=rules,
        parts=parts,
        probe=probe,
        degree=degree,
        distinct=True,
        guards=guards,
        sample=example,
        full=bounds,
        live_rate=r,
        step_rate=step_rate,
        tail_rate=max(r, 1) + step_rate,
        open=pending,
    )


def weighted():
    from .discover import simplify
    from .guards import neighbourhood

    pattern = neighbourhood(1, 1, [])
    join = simplify(pattern, depth=1)["rule"]
    return certificate([join], pair_limit=4)


def routes(catalog):
    """Charge the old private names once, even when adding selectors."""
    from .pattern import grouped, head_template

    result = {}
    for key, fold in catalog["rules"].items():
        if fold["minimum"] >= len(key.split()):
            continue
        pattern = head_template("weighted", key.split(), dirty=False)
        rule = dict(pattern=pattern, actions=[grouped(pattern, fold)])
        part, error = infer(rule, "variable", charge_once=True)
        require(part is not None, f"unaccounted fold {key}: {error}")
        result[key] = part
    return result
