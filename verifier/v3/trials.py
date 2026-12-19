"""Optional, self-contained audit of the finite Priority trial catalogue.

The universal proof does not depend on these experiments. This reader
reconstructs the candidate set and the applicability of each program,
including every rejected trial, without the generator or the optimizer.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod

from synthesis.language import digest, encode, fields, read_json, require
from verifier.v2.fold import minimal, minimum_size, supports
from .priority import cleanup, features, program, transitions


@lru_cache(1024)
def centres(rows, by):
    count = Counter(l for c, _ in rows for l in c)
    ids = sorted({abs(l) for l in count})
    if by == "max-degree":
        ids.sort(key=lambda i: -count[i]-count[-i])
    return tuple(i if count[i] >= count[-i] else -i for i in ids)


@lru_cache(4096)
def sites(rows, x):
    return tuple(c for c, _ in rows if x in c or -x in c)


@lru_cache(4096)
def matrix(rows, x, y):
    return tuple(tuple(1 if v in c else -1 if -v in c else 0 for v in (x, y))
                 for c, _ in rows if {x, -x, y, -y}.intersection(c))


@lru_cache(None)
def dominance(pattern):
    """For each row, a mask of the old rows whose guarantees it preserves."""
    hits = [frozenset(i for i, head in enumerate(pattern)
                      if any(s and (s > 0) == bool(r & (1 << j)) for j, s in enumerate(head)))
            for r in range(4)]
    return tuple(sum(1 << r for r, old in enumerate(hits) if old <= new) for new in hits)


def covers(masks, groups):
    bits = 0
    for group in groups:
        for i in group:
            bits |= masks[i]
    return bits == 15


@lru_cache(None)
def products(masks):
    # With two variables every proper product is a singleton or a pair.
    # An irredundant cover of four rows contains at most four products.
    choices = sorted([g for k in (1, 2) for g in combinations(range(4), k)],
                     key=lambda g: sum(1 << r for r in g))
    return [family for size in range(1, 5) for family in combinations(choices, size)
            if covers(masks, family) and
            not any(covers(masks, family[:i]+family[i+1:]) for i in range(size))]


def fold_bound(pattern):
    for column in zip(*pattern):
        if not (3 <= sum(map(abs, column)) <= 5 and -1 in column and 1 in column):
            return None
    heads = {j: [i*s for i, s in enumerate(pair, 1) if s] for j, pair in enumerate(pattern, 1)}
    optimum = minimum_size(minimal(set(supports(heads, [1, 2]))))
    return optimum if optimum < len(pattern) else None


def catalogue(rows, cfg):
    """Enumerate programs from incident positions and all permitted selectors."""
    limits, actions = cfg["limits"], cfg["actions"]
    for by in cfg["select"]:
        for index, x in enumerate(centres(rows, by)[:limits["centres"]]):
            base = dict(by=by, index=index)
            if "assign-both" in actions:
                yield dict(base, op="assign-both")
                if limits["branch_depth"]:
                    for second in cfg["select"]:
                        yield dict(base, op="assign-both", then=dict(by=second, index=0, op="assign-both"))
            if "unit-dominance" in actions:
                for s in (-1, 1):
                    yield dict(base, op="unit-dominance", sign=s)
            if not limits["inspections"]:
                continue
            if "boundary" in cfg["inspect"] and "table" in actions:
                yield dict(base, op="table", boundary=limits["boundary"])
            if "expose-neighbour" not in cfg["inspect"] or limits["variables"] < 2:
                continue
            local = sites(rows, x)
            rare = [c for c in local if -x in c]
            for i, c in enumerate(local):
                for j, y in enumerate(l for l in c if abs(l) != abs(x)):
                    view = dict(base, site=i, other=j)
                    if "assign-both" in actions:
                        yield dict(view, op="neighbour")
                    if "minority" in actions and rare == [c]:
                        yield dict(view, op="minority")
                    pattern = matrix(rows, x, y)
                    if "group-cover" in actions:
                        for family in products(dominance(pattern)):
                            yield dict(view, op="group-cover", groups=family)
                    if "fold" in actions and fold_bound(pattern) is not None:
                        # Accept any correct shortest encoding of this pattern.
                        yield dict(view, op="fold", matrix=pattern)


def available(rows, action):
    pool = centres(rows, action["by"])
    if action["index"] >= len(pool):
        return False
    x = pool[action["index"]]
    local = sites(rows, x)
    op = action["op"]
    if op == "assign-both":
        return True
    if op == "unit-dominance":
        lit = x*action["sign"]
        return sum(w for c, w in rows if c == (lit,)) >= sum(w for c, w in rows if -lit in c)
    if op == "table":
        return len({abs(l) for c in local for l in c})-1 <= action["boundary"]
    if action["site"] >= len(local):
        return False
    tail = [v for v in local[action["site"]] if abs(v) != abs(x)]
    if action["other"] >= len(tail):
        return False
    y = tail[action["other"]]
    if op == "minority":
        rare = [c for c in local if -x in c]
        return len(rare) == 1 and y in rare[0]
    if op == "group-cover":
        return covers(dominance(matrix(rows, x, y)), action["groups"])
    if op == "fold":
        return encode(matrix(rows, x, y)) == encode(action["matrix"])
    return op == "neighbour"


def nondominated(points):
    """Same-arity, lexicographically paired calls. Smaller q powers and
    larger auxiliary powers can only decrease the contribution."""
    def better(a, b):
        return a != b and len(a) == len(b) and all(
            i[0] <= j[0] and all(x >= y for x, y in zip(i[1:], j[1:])) for i, j in zip(a, b))
    return sorted(b for b in points if not any(better(a, b) for a in points))


def audit(tree, cfg, directory):
    parents = {name: tuple(cleanup([(tuple(c), w) for c, w in item["source"]], item["cleanup"])[1])
               for name, item in tree["examples"].items()}
    wanted = {encode(p) for rows in parents.values() for p in catalogue(rows, cfg)}
    traces = {}
    with (directory/"trial-cleanups.jsonl").open(encoding="utf-8") as stream:
        for record in map(read_json, stream):
            fields(record, ["input", "cleanup"])
            key = record["input"]
            require(key not in traces, "duplicate trial cleanup")
            traces[key] = record["cleanup"]
    cleanups = len(traces)

    @lru_cache(None)
    def residual(raw):
        key = digest(raw)
        require(key in traces, "missing trial cleanup")
        _, rows = cleanup(raw, traces.pop(key))
        return tuple(rows)

    def simulate(rows, action):
        if not available(rows, action):
            return None
        calls = []
        for _, raw in transitions(rows, action):
            child = residual(tuple(raw))
            if len(child) >= len(rows):
                return None
            if "then" in action:
                follow = simulate(child, action["then"])
                if follow is None:
                    return None
                calls.extend(follow)
            else:
                calls.append(child)
        return calls

    keys = "qABCUVDE" if cfg["domain"].get("marked") else ("qABCUVD" if "short" in tree else "qABCUV")
    point = tuple(Fraction(*tree.get("short", tree["control"][0])["bases"][k]) for k in keys)

    @lru_cache(None)
    def value(powers):
        return sum(prod(b**p for b, p in zip(point, effect)) for effect in powers)

    @lru_cache(None)
    def vector(rows):
        return features(rows, len(point))

    best = {k: {} for k in parents}
    chosen = {}
    for k, item in tree["examples"].items():
        proposals = list(item["alternatives"].values())
        if "trial" in item:
            proposals.append(item["trial"])
        chosen[k] = {(encode(a["program"]), encode(a["effects"])) for a in proposals}
    feasible = Counter()
    scenarios = {k: set() for k in parents}
    count = 0
    limits = cfg["limits"]
    with (directory/"effects.jsonl").open(encoding="utf-8") as stream:
        for record in map(read_json, stream):
            fields(record, ["program", "effects"])
            action, effects = record["program"], record["effects"]
            program(action, cfg, limits["branch_depth"], limits["inspections"])
            template = action.copy()
            if action["op"] == "fold":
                require(len(template.pop("groups")) == fold_bound(action["matrix"]), "nonminimal trial fold")
            key, action_key = encode(template), encode(action)
            require(key in wanted, "duplicate or unexpected trial program")
            wanted.remove(key)
            count += 1
            require(effects.keys() == parents.keys(), "wrong trial input set")
            category = "two-step" if "then" in action else action["op"]
            for name, rows in parents.items():
                calls = simulate(rows, action)
                if calls is None:
                    require(effects[name] is None, "inapplicable trial")
                    continue
                powers = tuple(tuple(a-b for a, b in zip(vector(child), vector(rows))) for child in calls)
                verified = encode(powers)
                require(verified == encode(effects[name]), "incorrect trial effects")
                feasible[name] += 1
                scenarios[name].add(tuple(sorted(powers)))
                price = value(powers)
                best[name][category] = min(price, best[name].get(category, price))
                chosen[name].discard((action_key, verified))
    require(not wanted, f"incomplete trial catalogue, missing {len(wanted)} programs")
    require(not traces, "unused trial cleanup")
    for name, item in tree["examples"].items():
        require(not chosen[name], "reported action outside trial catalogue")
        prices = {k: value(tuple(map(tuple, t["effects"]))) for k, t in item["alternatives"].items()}
        require(best[name] == prices, "incorrect best category price")
    pareto = {k: nondominated(points) for k, points in scenarios.items()}
    return dict(programs=count, cleanups=cleanups, feasible=dict(feasible),
                applications=sum(feasible.values()), rejected=len(parents)*count-sum(feasible.values()),
                pareto={k: dict(size=len(v), sha256=digest(v)) for k, v in pareto.items()},
                scenarios={k: len(v) for k, v in scenarios.items()})
