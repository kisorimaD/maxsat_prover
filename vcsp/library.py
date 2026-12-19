"""Reusable local actions and bounded lookahead across matching configurations."""

from functools import lru_cache

from verifier.vcsp.library import applicable, library
from verifier.vcsp.steps import state_id

from .core import INF, Formula, integer, require
from .embedding import instantiate, lit, matches, restore
from .local import effects
from .measure import rank
from .pattern import RULE, names
from .reduce import apply, lift
from .windows import alternatives, examples


def entry(identifier, rule, outside=(), tests=(), origin="manual", derivation=()):
    return dict(
        id=identifier,
        rule=rule,
        outside=list(outside),
        tests=list(tests),
        origin=origin,
        ranking_effects=effects(rule["pattern"], rule["actions"], outside),
        derivation=list(derivation),
    )


def bundle(entries, pending=()):
    return dict(format="vcsp-library-1", entries=list(entries), open=list(pending))


def projection(identifier, profile, spec, *, tests=(), origin="manual"):
    """Search for a checked projection at each matching occurrence.

    Unlike a fixed identity, existence alone makes no claim that a
    cheaper right hand side will be found on a particular instance.
    """
    return dict(id=identifier, profile=profile, window=spec, tests=list(tests), origin=origin)


def profile(item):
    if "pattern" in item:
        return item["pattern"]["profile"]
    return item["profile"] if "window" in item else item["rule"]["pattern"]["profile"]


def present(item, f):
    if "window" in item:
        return next(examples(f, item["window"]), None) is not None
    return next(matches(f, item.get("rule", item)["pattern"], item["outside"]), None) is not None


def unpack(doc):
    if doc.get("format") == "vcsp-impact-1":
        from verifier.vcsp.impact import replay

        require(replay(doc)["status"] == "verified", "unresolved bound")
        doc = doc["library"]
    if doc.get("format") == RULE:
        doc = bundle([entry("local", doc)])
    elif doc.get("format") in ("vcsp-window-family-1", "vcsp-window-1"):
        from verifier.vcsp.dispatch import verify

        require(verify(doc)["status"] == "verified", "invalid window source")
        if "input" in doc:
            target, tests = doc["input"]["profile"], [doc["query"]]
        else:
            target, tests = doc["profile"], doc["tests"]
        doc = bundle(
            [
                projection(f"project-{i}", target, test["window"], origin="synthesized")
                for i, test in enumerate(tests, 1)
            ]
        )
    require(library(doc)["status"] == "verified", "open library")
    return doc["entries"]


def projections(item, f):
    from verifier.vcsp.steps import check_patch

    if f.profile != profile(item) or not applicable(item, f):
        return
    for hit in examples(f, item["window"]):
        for move in alternatives(f, hit):
            if rank(apply(f, move)) >= rank(f):
                continue
            child = check_patch(f, move, selectors=2)
            yield item, move, [(child, lambda xs, move=move: lift(f, move, xs))]


def bindings(entries, f, *, max_matches=None):
    count = 0
    for item in entries:
        if "pattern" in item:
            continue
        if "window" in item:
            for result in projections(item, f):
                yield result
                count += 1
                if max_matches and count >= max_matches:
                    return
            continue
        rule = item["rule"]
        p = rule["pattern"]
        bound = any(q.get("bind") for q in item["tests"])
        if not bound and not applicable(item, f):
            continue
        for match in matches(f, p, item["outside"]):
            if bound and not applicable(item, f, match):
                continue
            calls = []
            roles = dict(zip(sorted(names(p)), match["roles"]))
            for a in rule["actions"]:
                pins = {lit(roles, x) for x in a["pin"]}
                if any(-x in pins for x in pins):
                    break
                child = instantiate(f, p, a, match, item["outside"])
                calls.append((child, lambda xs, a=a, p=p, match=match: restore(f, p, a, match, xs)))
            if len(calls) == len(rule["actions"]) and all(rank(g) < rank(f) for g, _ in calls):
                yield item, match, calls
                count += 1
                if max_matches and count >= max_matches:
                    return


def compose(f, doc, point, *, depth=2, limit=500, force=False):
    """Minimum observed sum for a fixed ranking, allowing an expensive prefix.

    The leaf marker means hand back to the enclosing solver. Limiting the
    search can only discard candidates, never justify a negative premise.
    """
    entries = unpack(doc)
    from .counts import Scores

    scores = Scores(f, entries, point)
    integer(depth, 1, 10)
    integer(limit, 1)
    stats = dict(explored=0, truncated=False)

    @lru_cache(None)
    def visit(state, left):
        tag = state_id(state)
        price = scores.price(f, state)
        extra = scores.evidence(state)
        leaf = price, dict(state=tag, leaf=True, **extra)
        if not left or not price:
            return leaf
        best = None if force and left == depth else leaf
        for item, match, calls in bindings(entries, state):
            if stats["explored"] >= limit:
                stats["truncated"] = True
                break
            stats["explored"] += 1
            sons = [visit(g, left - 1) for g, _ in calls]
            cost = sum(x for x, _ in sons)
            if best is None or cost < best[0]:
                best = (
                    cost,
                    dict(
                        state=tag, use=item["id"], match=match, children=[child for _, child in sons], **extra
                    ),
                )
        return best or leaf

    value, tree = visit(f, depth)
    require(not force or "use" in tree, "no applicable progressing action")
    return dict(
        format="vcsp-composition-1", library=bundle(entries), input=f.data(), point=point, tree=tree
    ), dict(price=str(value), **stats)


def apply_tree(doc, solver, *, source=None):
    """Execute a verified composition with an external exact solver at its leaves."""
    from verifier.vcsp.library import replay

    replay(doc, source=source)
    entries = {item["id"]: item for item in doc["library"]["entries"]}

    def visit(state, node):
        if "leaf" in node:
            return solver(state)
        item = entries[node["use"]]
        if "window" in item:
            move = node["match"]
            value, xs = visit(apply(state, move), node["children"][0])
            return value, lift(state, move, xs) if value != INF else None
        rule = item["rule"]
        result = INF, None
        for a, subtree in zip(rule["actions"], node["children"]):
            child = instantiate(state, rule["pattern"], a, node["match"])
            cost, answer = visit(child, subtree)
            if cost < result[0]:
                result = cost, restore(state, rule["pattern"], a, node["match"], answer)
        return result

    root = Formula.parse(doc["input"])
    value, ones = visit(root, doc["tree"])
    require(value == INF or root.value(ones) == value, "wrong restored assignment")
    return value, ones


def execute_prefix(doc, root, solver):
    """Solve residuals of a verified one-instance proof and unwind its edits."""
    if doc["format"] == "vcsp-composition-1":
        return apply_tree(doc, solver, source=root)
    if doc["format"] == "vcsp-window-1":
        from verifier.vcsp.windows import replay

        replay(doc, source=root)
        moves = [doc["patch"]] if doc["patch"] else []
    else:
        from verifier.vcsp.steps import replay

        require(doc["format"] == "vcsp-patches-1", "expected an instance proof as prefix")
        require(not doc["pins"], "a pinned subproblem does not cover the original instance")
        require(replay(doc, source=root)["status"] == "verified", "open prefix obligations")
        moves = doc["steps"]
    state, stack = root, []
    for move in moves:
        stack.append((state, move))
        state = apply(state, move)
    value, answer = solver(state)
    if value != INF:
        for state, move in reversed(stack):
            answer = lift(state, move, answer)
    return value, answer
