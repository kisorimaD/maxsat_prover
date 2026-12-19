"""Local incidence calculus for structural counters.

All claims concern a single successful application, before any subsequent
normalization. A certificate gives small packings *inside* the edit. The
checker bounds crossings and unchanged exterior occurrences without having
to enumerate an exterior or assign a length to an opaque tail.
"""

from dataclasses import dataclass
from fractions import Fraction

from vcsp.core import fields, integer, literals, require
from vcsp.pattern import names, new_names

from .counts import left, split
from .library import library
from .steps import canonical


def lengths(p, tags, known):
    lo = hi = known
    for t in tags:
        a, b = p["tails"][t]
        lo += a
        hi = None if b is None or hi is None else hi + b
    return lo, hi


@dataclass(frozen=True)
class Slot:
    op: str
    head: tuple
    tags: tuple
    cost: object
    low: int
    high: object
    stable: bool
    certain: bool


def surfaces(p, action):
    """Symbolic counterparts of the source and residual block in instantiate().

    Virtual positions in the latter enumerate keep, possible unspent layers
    and emit, in this order. A stable position carries all its listed labels.
    It can still vanish if the concatenation is empty.
    """
    src, dst = [], []
    pins = set(action["pin"])
    public = bool(set(map(abs, pins)) - set(p["private"]))
    layer = p["weights"] == "layer"
    for i, (op, head, t) in enumerate(p["rows"]):
        tags = (t,) if t and p["tails"][t][1] != 0 else ()
        w = p["weights"]
        cost = w[i] if isinstance(w, list) else "*" if layer else w
        src.append(Slot(op, tuple(head), tags, cost, *lengths(p, tags, len(head)), True, True))

    def put(op, head, tags, cost, optional=False):
        if any((x if op == "or" else -x) in pins for x in head):
            return
        rest = tuple(x for x in head if x not in pins and -x not in pins)
        lo, hi = lengths(p, tags, len(rest))
        if hi == 0:
            return
        # A pinned public name can also occur in an opaque tail. In
        # Min-Ones it may additionally coincide with another public role.
        stable = not optional and not (public and (tags or p["profile"] == "minones"))
        dst.append(Slot(op, rest, tags, cost, lo if stable else 0, hi, stable, stable and lo > 0))

    for i in action["keep"]:
        row = src[i]
        put(row.op, row.head, row.tags, row.cost)
    limit = 0
    if layer:
        for i, row in enumerate(src):
            if i not in action["keep"]:
                size = len(dst)
                put(row.op, row.head, row.tags, "*", True)
                limit += len(dst) - size
    for op, head, ids in action["emit"]:
        tags = tuple(t for i in ids for t in src[i].tags)
        if layer:
            tags = tuple(dict.fromkeys(tags))
        cost = min(src[i].cost for i in ids) if ids else "hard"
        put(op, head, tags, cost)
    # If all n layer residues are listed, at least one source exhausts
    # its weight. Otherwise a kept/deleted slot may already account for it.
    max_output = len(dst) - int(limit == len(src))
    return src, dst, max_output, public


def uncovered(p, dst):
    """How many old exterior names could lose their last edited incidence?"""
    carried = {abs(x) for r in dst if r.stable for x in r.head}
    tags = {t for r in dst if r.stable for t in r.tags}
    unplaced = names(p) - set(p["private"]) - carried
    return lengths(p, set(p["tails"]) - tags, len(unplaced))[1]


def embedding(p, slots, closed, spec, hit):
    """Check one substitution that works for every realization of the tails."""
    fields(hit, "roles", "positions")
    indices = hit["positions"]
    require(
        type(indices) is list
        and indices
        and all(integer(j, 0, len(slots) - 1) >= 0 and slots[j].certain for j in indices)
        and len(set(indices)) == len(indices),
        "packing uses uncertain or repeated positions",
    )
    require(type(hit["roles"]) is list, "invalid packing roles")
    values = literals(hit["roles"])
    if "window" in spec:
        w = spec["window"]
        picked = set(values)
        require(
            len(picked) == len(values) and picked <= closed and w["roles"][0] <= len(picked) <= w["roles"][1],
            "invalid internal positions",
        )
        covered = set()
        actual, ext, tags, dirty = [], set(), set(), 0
        for i, row in enumerate(slots):
            vs = set(map(abs, row.head))
            if not vs.isdisjoint(picked):
                covered.update(vs & picked)
                actual.append(i)
                ext.update(vs - picked)
                tags.update(row.tags)
                dirty += int(bool(row.tags or vs - picked))
        require(
            covered == picked and indices == actual and w["slots"][0] <= len(actual) <= w["slots"][1],
            "missing window incidence",
        )
        if w["dirty"] is not None:
            require(dirty <= w["dirty"], "window may have excess dirty positions")
        if w["ports"] is not None:
            width = lengths(p, tags, len(ext))[1]
            require(width is not None and width <= w["ports"], "unbounded window boundary")
        return set(indices)

    t = spec["pattern"]
    require(not spec["outside"] and len(t["rows"]) == len(indices), "incomplete symbolic occurrence")
    roles = sorted(names(t))
    require(
        len(values) == len(roles) == len(set(map(abs, values)))
        and (p["profile"] != "minones" or all(v > 0 for v in values)),
        "invalid symbolic roles",
    )
    binding = dict(zip(roles, values))
    protected = {abs(binding[v]) for v in t["private"]}
    require(protected <= closed, "external name claimed to be private")
    for j, row in enumerate(slots):
        require(j in indices or protected.isdisjoint(map(abs, row.head)), "external private occurrence")
    repeated = {}
    for i, ((op, args, tag), j) in enumerate(zip(t["rows"], indices, strict=True)):
        row = slots[j]
        require(op == row.op, "different gate type")
        if type(t["weights"]) is list:
            require(t["weights"][i] == row.cost, "unproved fixed weight")
        rest = list(row.head)
        for x in args:
            v = binding[abs(x)] * (1 if x > 0 else -1)
            require(v in rest, "exposed literal not guaranteed")
            rest.remove(v)
        require(protected.isdisjoint(map(abs, rest)), "private occurrence hidden in a tail")
        a, b = lengths(p, row.tags, len(rest))
        lo, hi = t["tails"][tag] if tag else (0, 0)
        require(lo <= a and (hi is None or b is not None and b <= hi), "unproved tail width")
        if tag:
            key = (tuple(sorted(rest)), tuple(sorted(row.tags)))
            require(repeated.setdefault(tag, key) == key, "unproved tail identity")
    return set(indices)


def pack(p, slots, closed, spec, witnesses):
    require(type(witnesses) is list, "missing internal packing")
    used = set()
    for hit in witnesses:
        block = embedding(p, slots, closed, spec, hit)
        require(used.isdisjoint(block), "overlapping guaranteed copies")
        used.update(block)
    return len(witnesses)


def parent_range(item, spec, mode, cap, guaranteed):
    """Infer a range for the count before the edit from successful guards."""
    lo = max(guaranteed, int(left(item) == spec))
    hi = None
    for test in item["tests"]:
        if "count" in test and test["count"] == spec:
            a, b = test["between"]
            # Counting all supports dominates counting a packing. Positive
            # existence transfers both ways, but not a lower bound of two.
            lo = max(lo, a if mode == "supports" or test["mode"] == mode else int(a > 0))
            if b is not None and (mode == "disjoint" or test["mode"] == mode or b == 0):
                hi = b if hi is None else min(hi, b)
        elif (
            "pattern" in test
            and test["pattern"] == spec.get("pattern")
            and test["outside"] == spec.get("outside")
        ) or ("window" in test and test["window"] == spec.get("window")):
            if test["exists"]:
                lo = max(1, lo)
            elif not test.get("bind"):
                hi = 0
    require(hi is None or lo <= hi, "inconsistent guard on counted pattern")
    return [lo, hi] if cap is None else [min(lo, cap), cap if hi is None else min(hi, cap)]


def widths(spec):
    t = spec["pattern"]
    for op, head, tag in t["rows"]:
        yield (op, *lengths(t, [tag] if tag else [], len(head)))


def affected(slots, spec):
    if "window" in spec:
        return len(slots)
    return sum(
        any(
            row.op == op and (b is None or row.low <= b) and (row.high is None or a <= row.high)
            for op, a, b in widths(spec)
        )
        for row in slots
    )


def intersect(x, y):
    if x is None:
        return y
    return x if y is None else min(x, y)


def interval(item, subject, old, new, before, after, public, missing, d):
    """Derive Δ >= min(ceiling, max(floor, line - slope * extra)) and Δ <= upper.

    None means the corresponding endpoint is infinite. 'extra' counts
    exterior positions erased in addition to the d already guaranteed.
    """
    spec, mode, cap = subject
    a, b = parent_range(item, spec, mode, cap, old)
    floor = None if b is None else new - b
    ceiling = None if cap is None else cap - b
    upper = None if cap is None else cap - a
    slope = 0
    line = None
    is_window = "window" in spec
    packing = mode == "disjoint" or (not is_window and len(spec["pattern"]["rows"]) == 1)
    if packing and not spec.get("outside"):
        # An exterior loss from a public pin is paid by one further
        # disappearance only if affected rows cannot merely shrink.
        small = not is_window and all(y is not None and y <= 1 for _, _, y in widths(spec))
        allows_empty = not is_window and any(x == 0 for _, x, _ in widths(spec))
        if not public or small:
            slope = int(public or (allows_empty and "rule" in item))
            line = new - before - slope * d
        if not public:
            aliases = missing if (is_window or spec["pattern"]["private"]) else 0
            if aliases is not None:
                gain = after + aliases - old
                # A saturated parent could have more than cap copies.
                if cap is not None and b == cap:
                    gain = max(0, gain)
                upper = intersect(upper, gain)
    return dict(
        parent=[a, b],
        before=before,
        after=after,
        old=old,
        new=new,
        floor=floor,
        ceiling=ceiling,
        line=line,
        slope=slope,
        upper=upper,
    )


def lower(bound, extra):
    x = bound["line"]
    if x is not None:
        x -= bound["slope"] * extra
    low = bound["floor"]
    if low is not None:
        x = low if x is None else max(low, x)
    if x is None:
        return None
    return intersect(x, bound["ceiling"])


def charge(prices, dm, dk, bounds):
    q = prices.get("m", Fraction(1))
    if "k" in prices and dk is None:
        return dict(open="unproved budget change for dynamic projection")
    factor = prices["k"] ** dk if "k" in prices else Fraction(1)
    points = {0}
    tail = 1 / q
    for key, b in bounds.items():
        u = prices[key]
        if u > 1 and b["upper"] is None:
            return dict(open=f"{key}: unbounded creation")
        if u < 1:
            if lower(b, 0) is None:
                return dict(open=f"{key}: unbounded loss")
            if b["slope"]:
                for limit in (b["floor"], b["ceiling"]):
                    if limit is not None:
                        points.add(max(0, b["line"] - limit))
                if b["floor"] is None:
                    tail /= u
    if tail > 1:
        return dict(open="insufficient price for exterior losses")
    # Between consecutive kinks the price is geometric. After the last
    # one the ratio is tail <= 1, including the case of equality.
    values = []
    for extra in sorted(points):
        cost = factor * q ** (dm - extra)
        for key, b in bounds.items():
            u = prices[key]
            if u != 1:
                cost *= u ** (lower(b, extra) if u < 1 else b["upper"])
        values.append(cost)
    return dict(extra=sorted(points), costs=list(map(str, values)), tail=str(tail), price=str(max(values)))


def inference(item, index, subjects, prices, proofs):
    fields(proofs, *subjects)
    dk = None
    if "rule" in item:
        p = item["rule"]["pattern"]
        act = item["rule"]["actions"][index]
        src, dst, n, public = surfaces(p, act)
        missing = uncovered(p, dst)
        d = int(bool(set(item["outside"]) & set(act["pin"])))
        dm = n - len(src) - d
        if p["profile"] == "minones":
            # Private roles are distinct from every port. Several public
            # roles fixed to one may refer to a single actual variable.
            ones = {v for v in act["pin"] if v > 0}
            dk = -len(ones.intersection(p["private"])) - int(bool(ones.difference(p["private"])))
    else:
        # check_patch requires rank to decrease and does not change any
        # exterior position. Every output name is local or fresh.
        n = item["window"]["slots"][1]
        d = dm = 0
        public = False
        missing = item["window"]["ports"]
    bounds = {}
    for key, subject in subjects.items():
        spec = subject[0]
        evidence = proofs[key]
        fields(evidence, "old", "new")
        if "rule" in item:
            closed = set(p["private"])
            old = pack(p, src, closed, spec, evidence["old"])
            new = pack(p, dst, closed | new_names(p, act), spec, evidence["new"])
            before = affected(src, spec)
            after = min(n, affected(dst, spec))
        else:
            require(evidence == dict(old=[], new=[]), "no fixed surfaces for a projection search")
            old = new = 0
            before = after = n
        bounds[key] = interval(item, subject, old, new, before, after, public, missing, d)
    return dict(
        m=dm,
        k=dk,
        exterior=d,
        pins_outside=public,
        uncovered=missing,
        bounds=bounds,
        **charge(prices, dm, dk, bounds),
    )


def parameters(doc, point):
    require(library(doc)["status"] == "verified", "unresolved library")
    rules = {e["id"]: e for e in doc["entries"]}
    profiles = {v["profile"] if "window" in v else v["pattern"]["profile"] for v in map(left, rules.values())}
    require(len(profiles) == 1, "one profile required")
    profile = profiles.pop()
    basic, custom, prices = split(point, rules, profile)
    require(
        basic and set(basic) <= {"m", "k"} and min(basic.values()) >= 1,
        "impact uses m, Min-Ones k (bases >= 1) and structural counters",
    )
    applicable = [e for e in rules.values() if "pattern" not in e]
    require(applicable, "no applicable rules in library")
    return profile, applicable, custom, prices


def replay(doc):
    fields(doc, "format", "library", "point", "steps")
    require(doc["format"] == "vcsp-impact-1" and type(doc["steps"]) is list, "unknown impact format")
    profile, items, subjects, prices = parameters(doc["library"], doc["point"])
    require(len(items) == len(doc["steps"]), "missing rule")
    result = {}
    pending = []
    for item, row in zip(items, doc["steps"], strict=True):
        fields(row, "id", "arms")
        key = item["id"]
        n = len(item["rule"]["actions"]) if "rule" in item else 1
        require(row["id"] == key and type(row["arms"]) is list and len(row["arms"]) == n, "missing arm")
        cost = Fraction()
        for index, child in enumerate(row["arms"]):
            fields(child, "packing", "claim")
            claim = inference(item, index, subjects, prices, child["packing"])
            require(canonical(child["claim"]) == canonical(claim), "incorrect incidence bound")
            if "open" in claim:
                pending.append(dict(id=key, arm=index, reason=claim["open"]))
            else:
                cost += Fraction(claim["price"])
        if not any(o["id"] == key for o in pending):
            result[key] = dict(price=str(cost), improves=cost < 1)
    return dict(
        status="incomplete" if pending else "verified",
        scope="implication",
        profile=profile,
        rules=result,
        open=pending,
    )
