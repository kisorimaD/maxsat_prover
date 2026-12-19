"""Recount structural observations and certify bounded disjoint packings."""

from collections import Counter
from itertools import combinations

from vcsp.core import PROFILES, fields, integer, literals, rational, require
from vcsp.measure import BASIC
from vcsp.pattern import names, validate, validate_window

from .predicates import occurrences
from .steps import canonical
from .windows import positions


def left(item):
    """Only explicit syntax and outside literals, without nested conditions."""
    if "window" in item:
        return dict(window=item["window"], profile=item["profile"])
    return dict(pattern=item.get("rule", item)["pattern"], outside=item["outside"])


def validate_left(spec, profile=None):
    if "window" in spec:
        fields(spec, "profile", "window")
        validate_window(spec["window"])
        p = spec["profile"]
    else:
        fields(spec, "pattern", "outside")
        body = spec["pattern"]
        validate(body)
        p = body["profile"]
        require(
            type(spec["outside"]) is list
            and (not spec["outside"] or p == "weighted")
            and set(map(abs, literals(spec["outside"]))) <= names(body) - set(body["private"]),
            "invalid counted outside occurrence",
        )
    require(p in PROFILES and (profile is None or profile == p), "different counter profile")


def mode_limit(mode, cap):
    require(mode in ("supports", "disjoint"), "unknown counting mode")
    if mode == "disjoint":
        integer(cap, 1, 32)
    elif cap is not None:
        integer(cap, 1)


def guard(test, profile=None):
    fields(test, "count", "mode", "between")
    validate_left(test["count"], profile)
    require(type(test["between"]) is list and len(test["between"]) == 2, "expected an inclusive range")
    lo, hi = test["between"]
    integer(lo)
    if hi is not None:
        integer(hi, lo)
    mode_limit(test["mode"], hi + 1 if hi is not None else max(1, lo))


def split(point, rules, profile):
    """Parse scalar prices and prices attached to left sides of entries."""
    require(type(point) is dict and point, "missing measure")
    basic, custom, prices = {}, {}, {}
    for key, spec in point.items():
        require(type(key) is str and key, "invalid feature name")
        if type(spec) is dict:
            require(key not in BASIC, "cannot shadow an existing feature")
            fields(spec, "of", "base", "mode", *(["cap"] if "cap" in spec else []))
            require(type(spec["of"]) is str and spec["of"] in rules, "unknown counted entry")
            subject = left(rules[spec["of"]])
            validate_left(subject, profile)
            mode_limit(spec["mode"], spec.get("cap"))
            custom[key] = (subject, spec["mode"], spec.get("cap"))
            prices[key] = rational(spec["base"])
        else:
            require(key in BASIC, "unknown scalar feature")
            require(key != "k" or profile == "minones", "k is a Min-Ones parameter")
            prices[key] = basic[key] = rational(spec)
        require(prices[key] > 0, "expected strictly positive bases")
    return basic, custom, prices


def supports(f, spec):
    if "window" in spec:
        w = spec["window"]
        a, b = w["roles"]
        return sorted(
            {
                tuple(rows)
                for k in range(a, min(b, len(f.variables)) + 1)
                for vars in combinations(sorted(f.variables), k)
                if (rows := positions(f, vars, w)) is not None
            }
        )
    return sorted(
        {tuple(sorted(hit["positions"])) for hit in occurrences(f, spec["pattern"], spec["outside"])}
    )


def maximum(rows, cap):
    # Compute only the value, independently of any proposed packing.
    masks = sorted({sum(1 << j for j in row) for row in rows}, key=int.bit_count)

    def visit(available, k):
        if not k or not available:
            return 0
        if k == 1:
            return 1
        best = 0
        for i, bits in enumerate(available):
            if len(available) - i <= best:
                break
            next_rows = [x for x in available[i + 1 :] if not x & bits]
            best = max(best, 1 + visit(next_rows, k - 1))
            if best == k:
                break
        return best

    return visit(masks, cap)


def check_guard(f, test):
    lo, hi = test["between"]
    rows = supports(f, test["count"])
    if test["mode"] == "supports":
        n = len(rows)
    else:
        n = maximum(rows, hi + 1 if hi is not None else lo)
    return n >= lo and (hi is None or n <= hi)


def verify(f, custom, counts):
    fields(counts, *custom)
    result = {}
    for key, (target, mode, cap) in custom.items():
        record = counts[key]
        fields(record, "supports", "value", "used")
        rows = supports(f, target)
        require(canonical(record["supports"]) == canonical(rows), "incomplete structural count")
        used = record["used"]
        if mode == "supports":
            require(used is None, "unexpected packing")
            n = len(rows) if cap is None else min(len(rows), cap)
        else:
            require(type(used) is list and len(used) <= cap, "invalid packing")
            union = set()
            for i in used:
                row = rows[integer(i, 0, len(rows) - 1)]
                require(union.isdisjoint(row), "positions used twice in one packing")
                union.update(row)
            n = len(used)
            require(n == cap or maximum(rows, n + 1) == n, "a larger packing exists")
        require(integer(record["value"]) == n, "incorrect value for counted feature")
        result[key] = n
    return result


def signatures(f, records):
    """Compare support contents as multisets, ignoring renumbered slots."""
    labels = [canonical(g.data()) for g in f.factors]
    return {
        key: Counter(tuple(sorted(labels[i] for i in row)) for row in item["supports"])
        for key, item in records.items()
    }
