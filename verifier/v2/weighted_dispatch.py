"""Independent checker for the fixed, fold-free priority dispatcher.

The profile authorizes structural theorems about position incidences.
No bound on a sum of branch costs is accepted as a theorem.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from pathlib import Path

from priority.format import branch_id
from ..formula import require_fields
from . import rational, pair

PROFILE = "weighted-priority-v2"
PROFILES = Path(__file__).resolve().parents[2] / "profiles"
POLICY_HASH = "1371644b783393dedf418d9168b81a229af6c3d44bc4ab0fa0c293f2286ae9c4"


def check(ok, what):
    if not ok:
        raise ValueError(what)


def same(actual, expected, what):
    # Avoid accepting True, 1.0 or a string in an integer position.
    check(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), what)


def decisions(policy):
    data = (PROFILES / "weighted_priority.json").read_bytes()
    check(hashlib.sha256(data).hexdigest() == POLICY_HASH, "unregistered policy version")
    same(policy, json.loads(data), "policy order or tie rule")
    graph = {node[0]: node[1:] for node in policy["nodes"]}

    def visit(name, facts):
        if name not in graph:
            yield name, facts
        else:
            scope, test, tie, yes, no = graph[name]
            yield from visit(yes, facts + [name])
            yield from visit(no, facts + ["!" + name])
    yield from visit("root", [])


@lru_cache(None)
def supports(mode, n):
    hist = Counter()
    if mode == "pair":
        cols = [seq for seq in product((-1, 0, 1), repeat=n)
                if -1 in seq and 1 in seq and seq.count(0) <= n-3]
        for x, y in product(cols, repeat=2):
            sets = {frozenset(i for i in range(n) if x[i] != a and y[i] != b)
                    for a, b in product((-1, 1), repeat=2)}
            opts = [s for s in sets if not any(t < s for t in sets)]
            check(sum(map(len, opts)) == len(set().union(*opts)), "overlapping pair options")
            key = tuple(sorted(map(len, opts)))
            check(key in ((0,), (1,), (1, 1, 1), (1, 1, 1, 1), (1, 1, 2)), "unknown pair form")
            hist[key] += 1
    elif mode == "widths":
        for widths in product(range(6), repeat=3):
            if min(widths[1:]) < 2:
                continue
            for old in (0, 1):
                binary = int(widths[0] == 0)
                if old and binary:
                    continue
                hist[sum(widths), binary, old, old] += 1
    else:
        positive = {0, 1, 2} if mode == "mixed" else {0, 1}
        slots = [frozenset(t) for d in (3, 4) for t in combinations(range(n), d)
                 if not (mode == "cubic" and d == 4)
                 and not (mode != "free" and d == 3 and positive <= set(t))]

        def extend(family, start, used, shared, triples):
            if mode == "mixed":
                for h in family:
                    if len(h) == 4 and h <= positive | shared:
                        if any(len(z) == 3 and z & h for z in family):
                            return
            hist[triples, len(family)-triples, len(shared)] += 1
            if len(family) < n:
                for i in range(start, len(slots)):
                    h = slots[i]
                    if all(len(h | old) >= 5 for old in family):
                        extend(family + (h,), i+1, used | h, shared | (used & h), triples + (len(h) == 3))
        extend((), 0, set(), set(), 0)
    return [list(k) + [v] for k, v in sorted(hist.items())]


def auxiliary(bases):
    q, a, b, c, u, v = bases
    # Mode switch: A <= B^4 implies A <= B^2 and C <= 1.
    yield "regime", [a/b**4, u/v, b, a/b]
    yield "ray", [1/q/b**2/v, 1/q/a/u, 1/q/b/u]
    # Injection n <= m, u <= n, at most one C lost per component.
    yield "components", [1/q/a/u/c]
    for high in (0, 1):
        for d in (1, 2):
            slots = 2*d+2
            if high:
                value = q**d * b**(2*slots) * v**slots
                growth = q * b**4 * v**2
            else:
                value = q**d * a**(1 if d == 1 else slots) * u**(2*d) * c
                growth = q * a**2 * u**2
            yield f"private-{high}-{d}", [1/value, 1/growth]
    yield "guard", [b, 1/q/b**6/v**3]
    yield "binary", [Fraction(2)/((q**2*b)**2)]
    yield "cover", [Fraction(2)/q**3/b**3, 1/(q*a*u)]
    # Phi = triples + their incident elements. Reject r or pick one.
    # A private triple frees all its elements on rejection. Otherwise
    # each selection shortens a further triple. Cube using t^3=2.
    for r in (1, 2, 3):
        reject, select = (r+3, r+3)
        common = Fraction((1+r)**3, 2**select)
        reject, select = (r+1, r+4)
        unequal = Fraction((2**((select-reject)//3) + r)**3, 2**select)
        yield f"phi-{r}", [common, unequal]
    yield "phi-tail", [Fraction(5, 4)**3 / 2]


def partitions(action):
    """Cover both integral drops, quotienting only allowed sign symmetries."""
    if action in ("tiny", "split", "one-port", "pair-reduce", "binary", "guard-delete", "cover", "impossible"):
        return
    families = [action]
    if action == "large":
        families += ["large-unit", "large-rare"]
    if action == "cubic-branch":
        families.append("cubic-unit")
    for f in families:
        for x, y in product(range(1, 10), repeat=2):
            if f.startswith("regular") or f in ("balanced-contact", "cubic-unit"):
                if x < y:
                    continue
            variants = [{}]
            if f in ("large-unit", "five-singleton", "singleton-branch"):
                if x < (6 if f == "large-unit" else 5):
                    continue
                if x == 5 and y == 1:
                    limit = 4 if f == "five-singleton" else 1
                    variants = [dict(binary=k) for k in range(limit+1)]
                if f == "singleton-branch" and x == 6 and y == 1:
                    variants = [dict(binary=k, triples=t) for k in (0, 1) for t in (1, 2)]
            elif f.startswith("cubic"):
                if x < 4 or y < 2 or (y == 2 and (x == 4 or f == "cubic-unit")):
                    continue
            elif y < 2:
                continue
            elif f.startswith("regular"):
                if x == 2 and f == "regular-contact":
                    continue
                if x == y == 2:
                    variants = [dict(binary=[i,j]) for i, j in product(range(3), repeat=2) if i <= j and i < 2]
                elif y == 2:
                    variants = [dict(unit=0), dict(unit=1)]
            elif x < 3:
                continue
            elif f.startswith(("large", "five")):
                if x == 3 and (f.endswith("rare") or (f == "large" and y == 2)):
                    continue
            elif f == "four-rare":
                if y == 2 and x != 4:
                    variants = [{("binary" if x == 3 else "last"): i} for i in (0, 1)]
            else:
                check(f in ("mixed-balanced", "balanced-contact"), "unknown family")
                if x == 3 and y == 2 and f == "mixed-balanced":
                    variants = [dict(other=1), dict(other=2)]
                if x == y == 3 or (y == 2 and (x == 4 or (x > 4 and f == "balanced-contact"))):
                    variants = [dict(unit=0), dict(unit=1)]
            for obs in variants:
                yield f, x, y, obs


def premises(f, x, y, obs, right):
    """Interpret the incidence lemmas in the selected decision context."""
    d = y if right else x
    unit = obs.get("unit", 0)
    binary = obs.get("binary", 0)
    s, excluded, private = 2, 0, 0
    triple, four = 0, 1
    pool = "free"
    moves = new = 0
    flag = -1
    if f.startswith(("large", "five")):
        four = flag = 0
        if f in ("large-unit", "five-singleton"):
            private = 1
            s = 1 if right else 5
            if x == 5 and y == 1:
                pool = "survive"
                if right:
                    new = binary
                else:
                    moves = binary + 2*(4-binary)
        else:
            triple = int(right and f.endswith("rare"))
            if not right:
                s = 4 if f.endswith("rare") else 3
            if x+y == 5:
                pool, moves = "survive", d
        excluded = s - triple
    elif f.startswith("regular"):
        flag, pool = 0, "regular"
        if y == 2:
            if x == 2:
                i, j = binary if not right else reversed(binary)
                moves, new, excluded = i+2*(2-i), j, 2
            else:
                private = unit
                s += int(not right and unit)
                excluded = s - private
                if right:
                    moves = excluded
                elif x == 3:
                    moves = 1 + unit
            flag = int(moves != 0)
    elif f.startswith("cubic"):
        triple, four = 1, 0
        flag = -int(d >= 7)
        s = 1 if right and f == "cubic-branch" else 2
        excluded = 1 if f == "cubic-unit" else s
        if s == 2:
            pool = "cubic"
        if (x, y) in ((4, 3), (5, 2)) and f == "cubic-branch":
            excluded = d
            if y == 2:
                if right:
                    new = 2
                else:
                    pool = "redirect"
        if (x, y) == (6, 2):
            excluded += 1
    elif f == "singleton-branch":
        private = 1
        s = excluded = 1 if right else 4
        if not right:
            pool = "mixed"
        if y == 1:
            if right:
                flag, new = 0, binary
            elif x == 5:
                moves = 2*2 + (1-binary)
                excluded += 1
            elif x == 6:
                if binary:
                    excluded += obs["triples"]-1
                    moves = 1
                else:
                    moves = obs["triples"]
    elif f == "four-rare":
        if right:
            excluded, triple = 1, 1
            if y == 2 and not obs.get("last"):
                # If the forced variable was a four its cost is B^-1
                # directly. Otherwise a surviving neighbour pays A/B.
                moves, new, flag = int(x <= 4), binary, 0
        else:
            pool = "last" if obs.get("last") else "positive"
            s = 3
            excluded = 3 if y == 2 and x != 4 else 2
            if x == 3:
                moves = (3*(2-binary) if y == 2 else 2)
            elif x == 4 and y == 2:
                moves = 1
    elif x == y == 3:
        if unit:
            private = 1
            s += int(not right)
            excluded = s-1
        else:
            excluded = 2
            if f == "balanced-contact":
                pool, flag = "regular", 0
            elif not right:
                moves = 1
    elif y == 2:
        private = unit
        contact = f == "balanced-contact"
        if right:
            moves = 1 + int(not unit and (x <= 4 or contact))
            new = 2 * int(obs.get("other") == 1)
            excluded = 2 if x == 3 or contact else 1
            if contact:
                excluded -= unit
                new += unit
        else:
            s += unit
            excluded = 2
            if x == 3:
                moves = 3 if contact else obs["other"]
                excluded += int(contact or moves == 1)
                if contact:
                    pool = "survive"
    if moves and flag < 0:
        flag = 0
    return dict(s=s, unavailable=list(range(min(s, excluded))), credit=max(0, excluded-s),
                private=private, fixed=[triple, four], pool=pool, moves=moves, created=new, flag=flag)


@lru_cache(1024)
def allocations(cubic, pool, d, s, private, triple_count):
    """Enumerate erased supports and all live resolution charges.

    Fill unused live edges with phantom losses. At large support sizes
    relax to Hall capacity and pair packing. All loss factors are <= 1.
    """
    result = set()
    for erased in range(s, d+1):
        slots = erased-private
        kind = pool if pool in ("mixed", "cubic") else "free"
        if slots <= 6 or (slots == 7 and kind == "cubic"):
            counts = supports(kind, slots)
        else:
            cap = min(slots, slots*(slots-1)//6) if pool == "mixed" else slots
            counts = [(i, slots-i, 0, 1) for i in range(cap+1)]
            if pool == "mixed" and slots == 7:
                # Only pairs *between triples* are forbidden to repeat.
                # A four may share two occurrences with a triple. In
                # the extremal packing 3*7 pairs exhaust all C(7,2).
                counts[-1] = (7, 0, 7, 1)
        for full3, full4, double, _ in counts:
            if pool in ("positive", "last") and erased == 3 and full3+full4:
                continue
            if pool == "mixed" and slots == 3 and full3+full4:
                continue
            if pool == "survive" and full3+full4:
                continue
            live = 0 if pool == "survive" else d-erased
            for join4 in range(live+1):
                join3 = live-join4
                i, j = full3+join3, full4+join4
                if cubic and j or pool == "regular" and i:
                    continue
                if pool == "redirect" and i+j > 2 or pool == "last" and i > 1:
                    continue
                if pool == "mixed" and (not i or (triple_count and i != triple_count)):
                    continue
                result.add((erased, full3, full4, join3, join4, double))
    return result


@lru_cache(4096)
def price(bases, exponents):
    result = Fraction(1)
    for base, exp in zip(bases, exponents):
        result *= base**exp
    return result


def effect(node, f, x, y, obs, side, bases):
    d = (x, y)[side]
    high = f.startswith(("large", "five"))
    require_fields(node, {"facts", "forest", "extra", "powers"}, "effect")
    p = premises(f, x, y, obs, bool(side))
    same(node["facts"], p, "unsupported local fact or reused unit slot")
    check(type(node["extra"]) is int and isinstance(node["forest"], list)
          and all(type(item) is int for item in node["forest"]), "invalid forest")
    budget = allocations(f.startswith("cubic"), p["pool"], d, p["s"], p["private"], obs.get("triples"))
    chosen = tuple(node["forest"])
    check(chosen in budget, "unjustified merger or double charge")
    worst = Fraction(0)
    selected = None
    for e, h, k, live3, live4, shared in budget:
        i, j = h+live3, k+live4
        net = p["created"] + p["credit"] + len(p["unavailable"]) - d
        gain = p["moves"]
        estimates = [(gain, net)]
        if p["pool"] == "mixed" and d == e == 8 and h == 7:
            # Three complete triples meet each of the seven positions.
            # Only the pivot's private (uncounted) unit can disappear.
            check(shared == 7 and not k and not live3 and not live4, "incomplete seven-slot packing")
            estimates = [(gain, 0)]
        if p["pool"] == "mixed" and y == 1:
            if x == 6 and not obs["binary"]:
                survivors = max(i, 6-2*i-3*j)
                estimates = [(survivors, net + (i if survivors == i else 0)),
                             (max(survivors, i+1), net)]
            if x == 7 and e == d and shared == e-1:
                estimates = [(gain, 0)]
        i += p["fixed"][0]
        j += p["fixed"][1]
        for extra, (g, units) in enumerate(estimates):
            powers = ((-d, 0, g-2*i-j, 0, 0, units) if high else
                      (-d, g-i, -j-g, p["flag"], units, 0))
            value = price(bases, powers)
            worst = max(worst, value)
            if chosen == (e, h, k, live3, live4, shared) and node["extra"] == extra:
                same(node["powers"], powers, "wrong feature difference")
                selected = value
    check(selected == worst, "uncovered more expensive forest")
    if d == 9:
        # Induction base of the unbounded ray. One more deletion can
        # lose one more variable and unit, with all other facts fixed.
        q, a, b, c, u, v = bases
        t, w = p["fixed"]
        capacity = d - p["private"]
        t += 0 if p["pool"] == "regular" else 1 if p["pool"] == "last" else capacity
        w += capacity if p["pool"] == "regular" else capacity-1 if p["pool"] == "last" else 0
        units = len(p["unavailable"]) - d
        envelope = ((-d, 0, -2*t-w, 0, 0, units) if high else
                    (-d, -t, -w, p["flag"], units, 0))
        check(price(bases, envelope) <= worst, "missing infinite-range base")
    return worst


def verify_priority(header, records):
    require_fields(header, {"kind", "format", "profile", "objective", "policy", "origin", "bases", "lemmas"},
                   "priority header")
    check(header["kind"] == "header" and header["profile"] == PROFILE and header["origin"] == "derived"
          and header["format"] == "local-proof-v2" and header["objective"] == "minimize-penalty",
          "wrong priority profile")
    lemma_data = (PROFILES / "priority_lemmas.json").read_bytes()
    lemmas = json.loads(lemma_data)
    same(header["lemmas"], lemmas, "unregistered lemma")
    require_fields(header["bases"], set("qABCUV"), "bases")
    bases = tuple(rational(header["bases"][k]) for k in "qABCUV")
    check(bases[0] > 1 and all(0 < x < 1 for x in bases[1:]), "invalid bases")
    paths = list(decisions(header["policy"]))
    number = 1

    def read(kind):
        nonlocal number
        number += 1
        row = next(records, None)
        check(isinstance(row, dict) and row.get("kind") == kind, f"line {number}: expected {kind}")
        return row

    for mode, sizes in [("pair", (3, 4)), ("free", range(7)), ("mixed", range(7)),
                        ("cubic", range(8)), ("widths", [3])]:
        for n in sizes:
            same(read("supports"), dict(kind="supports", id=f"{mode}/{n}", type=mode, slots=n, counts=supports(mode, n)),
                 f"support enumeration {mode}/{n}")
    for name, values in auxiliary(bases):
        item = dict(kind="induction", id=name, checks=list(map(pair, values)))
        if name in {"phi-1", "phi-2", "phi-3"}:
            n = int(name[-1])
            # All incident triples vanish. The first case loses three
            # elements on rejection, the other loses one further triple on selection.
            item["drops"] = [[n+3, n+3], [n+1, n+3+1]]
        same(read("induction"), item, f"induction {name}")
        check(all(value <= 1 for value in values), f"induction bound {name}")

    powers = {}
    costs, families, uses = {}, Counter(), {key: set() for key in lemmas}
    for action, path in paths:
        decision = "decision/" + path[-1]
        same(read("decision"), dict(kind="decision", id=decision, action=action, path=path),
             f"decision {action}")
        uses["cleanup"].add(decision)
        uses["induction"].add(decision)
        if action in ("pair-reduce", "one-port"):
            uses["private"].add(decision)
        if action == "guard-delete":
            uses["large"].add(decision)
        if action in ("binary", "cover"):
            uses["binary" if action == "binary" else "matching"].add(decision)
        for f, x, y, obs in partitions(action):
            location = branch_id(f, (x, y), obs)
            node = read("branch")
            try:
                require_fields(node, {"kind", "id", "decision", "family", "drops", "observations", "regimes", "rays",
                                      "effects", "cost"}, "branch")
                same([node["family"], node["drops"], node["observations"]], [f, [x, y], obs], "case split")
                check(node["id"] == location and node["decision"] == decision, "wrong decision reference")
                high = f.startswith(("large", "five"))
                modes = ("high", "switch") if high else ("low",)
                same(node["regimes"], list(product(modes, repeat=2)), "regime split")
                same(node["rays"], [i for i in (0, 1) if (x, y)[i] == 9], "unbounded drop")
                check(isinstance(node["effects"], list) and len(node["effects"]) == 2, "branch arity")
                total = sum(effect(n, f, x, y, obs, i, bases) for i, n in enumerate(node["effects"]))
                check(total == rational(node["cost"]) <= 1, f"mass {total}")
            except ValueError as exc:
                raise ValueError(f"line {number} {location}: {exc}") from exc
            families[f] += 1
            costs[location] = total
            powers[location] = [e["powers"] for e in node["effects"]]
            uses["forest"].add(decision)
            dependency = ("large" if high else "redirect" if f.startswith("cubic")
                          else "regular" if f.startswith("regular") else "singleton"
                          if f == "singleton-branch" else "contacts")
            uses[dependency].add(decision)
    tail = next(records,None)
    extras = {}
    if isinstance(tail,dict) and tail.get("kind")=="dual":
        from .tangent import verify_dual
        extras["dual"]=verify_dual(tail,bases,powers)
        number+=1
        tail=next(records,None)
    number+=1
    same(tail, {"kind": "root", "child": "root"}, "missing dispatcher root")
    check(not any(True for _ in records), "trailing data")
    maximum = max(costs.values())
    return dict(**extras, profile=PROFILE, origin="derived", status="conditional", open=0, nodes=number-2,
                q=pair(bases[0]), bases=header["bases"], families=dict(families), maximum=pair(maximum),
                tightest=[k for k, v in costs.items() if v == maximum], policy_sha256=POLICY_HASH,
                lemmas_sha256=hashlib.sha256(lemma_data).hexdigest(), optional_folds=False,
                lemmas=[dict(id=k+"-v1", scope=v[0], statement=v[1],
                             nodes=sorted(uses[k])) for k, v in lemmas.items()]), costs
