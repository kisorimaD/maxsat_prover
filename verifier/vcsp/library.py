"""Replay a library or an expanded, finite application tree from its root."""

from fractions import Fraction

from vcsp.core import INF, PROFILES, Formula, fields, literals, require
from vcsp.embedding import instantiate
from vcsp.measure import delta, rank, ratio
from vcsp.pattern import names, validate_window

from . import counts
from .local import verify
from .predicates import applicable, occurrence, validate_query
from .steps import canonical, check_patch, state_id
from .windows import occurrence as find_window
from .windows import positions


def ranking_effects(rule, outside):
    p = rule["pattern"]
    values = []
    for action in rule["actions"]:
        fixed = set(action["pin"])
        if p["profile"] == "minones":
            reserved = [
                args
                for _, args, ids in action["emit"]
                if len(args) == 2
                and not ids
                and min(args) > 0
                and not set(args).intersection(map(abs, fixed))
            ]
            values.append([-sum(v > 0 for v in fixed), len(reserved)])
            continue
        left = len(action["emit"])
        if p["weights"] == "layer":
            # At least one source exhausts its weight. Kept rows
            # already include their unspent contribution.
            left += len(p["rows"]) - max(1, len(action["keep"]))
        for i in action["keep"]:
            op, head, tag = p["rows"][i]
            settles = fixed.intersection(x if op == "or" else -x for x in head)
            remaining = set(map(abs, head)) - set(map(abs, fixed))
            if not settles and (remaining or (tag and p["tails"][tag][1] != 0)):
                left += 1
        values.append([left - len(p["rows"]) - int(bool(fixed.intersection(outside))), 0])
    return values


def library(data):
    fields(data, "format", "entries", "open")
    require(
        data["format"] == "vcsp-library-1"
        and type(data["entries"]) is list
        and type(data["open"]) is list
        and (data["entries"] or data["open"]),
        "invalid library",
    )
    known = set()
    searches = 0
    observations = 0
    for entry in data["entries"]:
        key = entry["id"]
        require(type(key) is str and key and key not in known, "duplicate rule ID")
        known.add(key)
        require(entry["origin"] in ("manual", "synthesized", "transferred"), "invalid attribution")
        if "pattern" in entry:
            fields(entry, "id", "pattern", "outside", "origin")
            counts.validate_left(counts.left(entry))
            observations += 1
            continue
        if "window" in entry:
            fields(entry, "id", "window", "profile", "tests", "origin")
            validate_window(entry["window"])
            require(entry["profile"] in PROFILES and type(entry["tests"]) is list, "bad projection profile")
            for test in entry["tests"]:
                if "count" in test:
                    counts.guard(test, entry["profile"])
                else:
                    validate_query(test)
            searches += 1
            continue
        fields(entry, "id", "rule", "outside", "tests", "origin", "ranking_effects", "derivation")
        verify(entry["rule"])
        p = entry["rule"]["pattern"]
        path = entry["derivation"]
        require(type(path) is list, "expected derivation")
        if path and type(path[0]) is list:
            from .refine import check_paths

            check_paths(p, entry["rule"]["actions"], path)
        elif path:
            require(entry["rule"]["actions"] == [path[-1]], "derivation ends in another rule")
            previous = len(p["rows"]), sum(len(h) for _, h, _ in p["rows"]), len(p["rows"])
            for step in path:
                # Each surface is a full local identity in the original
                # coordinates, so even intermediate names are rechecked.
                verify(dict(entry["rule"], actions=[step]))
                size = (
                    len(step["keep"]) + len(step["emit"]),
                    sum(len(p["rows"][i][1]) for i in step["keep"]) + sum(len(h) for _, h, _ in step["emit"]),
                    len(step["keep"]) + sum(len(g) for _, _, g in step["emit"]),
                )
                require(not step["pin"] and size < previous, "nonprogressing intermediate surface")
                previous = size
        require(not entry["outside"] or p["profile"] == "weighted", "unexpected guard")
        require(
            set(map(abs, literals(entry["outside"]))) <= names(p) - set(p["private"]),
            "invalid outside literal",
        )
        require(type(entry["tests"]) is list, "expected guards")
        for t in entry["tests"]:
            validate_query(t, p)
        require(
            canonical(entry["ranking_effects"])
            == canonical(ranking_effects(entry["rule"], entry["outside"])),
            "inconsistent local prices",
        )
    for draft in data["open"]:
        require(type(draft) is dict and "reason" in draft and draft["reason"], "missing open obligation")
        if "id" in draft:
            require(type(draft["id"]) is str and draft["id"] and draft["id"] not in known, "duplicate draft")
            known.add(draft["id"])
    return dict(
        status="incomplete" if data["open"] else "verified",
        scope="local-search"
        if searches
        else ("observations" if observations and observations == len(data["entries"]) else "local"),
        rules=len(data["entries"]) - searches - observations,
        **(dict(observations=observations) if observations else {}),
        **(dict(queries=searches) if searches else {}),
        open=len(data["open"]),
    )


def replay(doc, *, source=None):
    fields(doc, "format", "library", "input", "point", "tree")
    require(doc["format"] == "vcsp-composition-1", "unknown application format")
    require(library(doc["library"])["status"] == "verified", "library contains an unresolved case")
    rules = {e["id"]: e for e in doc["library"]["entries"]}
    root = Formula.parse(doc["input"])
    require(source is None or root == source, "different instance")
    basic, custom, prices = counts.split(doc["point"], rules, root.profile)
    stats = dict(nodes=0, leaves=0)
    initial = {}
    if custom:
        stats["counters"] = {k: dict(created=0, removed=0) for k in custom}

    def visit(f, node, parent=None):
        stats["nodes"] += 1
        require(node["state"] == state_id(f), "stale binding")
        current = None
        if custom:
            require("counts" in node, "missing structural counts")
            observed = counts.verify(f, custom, node["counts"])
            current = counts.signatures(f, node["counts"])
            for k, value in observed.items():
                item = stats["counters"][k]
                if parent is None:
                    initial[k] = item["initial"] = value
                else:
                    item["created"] += (current[k] - parent[k]).total()
                    item["removed"] += (parent[k] - current[k]).total()
            node = {k: v for k, v in node.items() if k != "counts"}
        if "leaf" in node:
            if "residual" in node:
                fields(node, "state", "leaf", "residual", "absent")
                require(Formula.parse(node["residual"]) == f, "different residual")
                absent = node["absent"]
                require(type(absent) is list and len(set(absent)) == len(absent), "invalid absences")
                for key in absent:
                    item = rules[key]
                    if "window" in item:
                        require(
                            item["profile"] == f.profile and find_window(f, item["window"]) is None,
                            "an asserted absent block occurs",
                        )
                        continue
                    p = item.get("rule", item)["pattern"]
                    require(
                        p["profile"] == f.profile and occurrence(f, p, item["outside"]) is None,
                        "an asserted absent shape occurs",
                    )
                stats["absences"] = stats.get("absences", 0) + len(absent)
            else:
                fields(node, "state", "leaf")
            require(node["leaf"] is True, "open node")
            stats["leaves"] += 1
            if f.offset == INF:
                return Fraction(0)
            change = delta(root, f, basic)
            if custom:
                change.update({k: observed[k] - initial[k] for k in custom})
            return ratio(change, prices)
        fields(node, "state", "use", "match", "children")
        entry = rules[node["use"]]
        require("pattern" not in entry, "an observation has no actions")
        require(type(node["children"]) is list, "expected a list of children")
        require(applicable(entry, f, node["match"]), "test fails in this subproblem")
        if "window" in entry:
            require(entry["profile"] == f.profile and len(node["children"]) == 1, "wrong window call")
            step, spec = node["match"], entry["window"]
            child = check_patch(f, step, selectors=2)
            require(
                spec["roles"][0] <= len(step["private"]) <= spec["roles"][1]
                and positions(f, step["private"], spec) == step["take"],
                "projection does not satisfy its existential query",
            )
            stats["projections"] = stats.get("projections", 0) + 1
            return visit(child, node["children"][0], current)
        rule = entry["rule"]
        require(len(node["children"]) == len(rule["actions"]), "incomplete alternatives")
        subtotal = Fraction(0)
        for act, edge in zip(rule["actions"], node["children"]):
            child = instantiate(f, rule["pattern"], act, node["match"], entry["outside"])
            require(rank(child) < rank(f), "cyclic or nondecreasing program")
            subtotal += visit(child, edge, current)
        return subtotal

    price = visit(root, doc["tree"])
    return dict(status="verified", scope="one-instance", price=str(price), improves=price < 1, **stats)
