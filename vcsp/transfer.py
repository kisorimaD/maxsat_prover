"""Cross-profile search on the same pair shapes, including four polarities.

The OR tails are independent literals. In Signed the first *raw* clause
has reward -2. Its representation is an AND with negated head and tail.
We only combine slots of one gate type. An unavailable translation is
different from a numerical counterexample.
"""

from functools import lru_cache
from itertools import permutations

from .core import INF, PROFILES, encoded, require
from .pairs import POINTS, decode, orient
from .pattern import action, template


def problem(profile, heads):
    rows, tails = [], {}
    for i, head in enumerate(heads):
        negative = profile == "signed" and i == 0
        tails[str(i)] = [1, 1]
        args = decode(head)
        rows.append(["and" if negative else "or", [-x for x in args] if negative else args, str(i)])
    return template(
        profile,
        rows,
        [1, 2],
        widths=tails,
        weights=[2] + [1] * (len(rows) - 1) if profile == "signed" else None,
    )


def translate(p, fold, code):
    if code.startswith("delete:"):
        drop = int(code.split(":")[1])
        return action(p, keep=[i for i in range(len(p["rows"])) if not drop >> i & 1])
    require(code in POINTS, "invalid signs")
    emit = []
    for h, group in zip(orient(fold["heads"], code), fold["groups"]):
        ops = {p["rows"][i][0] for i in group}
        if len(ops) != 1:
            return None
        op = next(iter(ops))
        body = decode(h, 3)
        emit.append([op, [-x for x in body] if op == "and" else body, group])
    return action(p, keep=[], emit=emit)


@lru_cache(maxsize=16384)
def one_row(profile, n, miss, charge, negative):
    # Nonnegative OR penalties. 'miss' is a tuple of OR masks which
    # require at least one true tail. 'negative' is the truth requirement
    # of the negative clause, or -1 if its head is already true.
    result = []
    for t in range(1 << n):
        if profile == "minones":
            result.append(charge if all(t & m for m in miss) else INF)
        else:
            result.append(sum(not (t & m) for m in miss) + 2 * bool(t & negative or negative < 0))
    return tuple(result)


def table(profile, n, heads, groups):
    rows = []
    for point in POINTS:
        miss, negative = [], 0
        for word, group in zip(heads, groups):
            ok = any(a == b for a, b in zip(point, word))
            m = sum(1 << i for i in group)
            if profile == "signed" and 0 in group:
                require(group == [0], "mixed signed tail group")
                negative = -1 if ok else m
            elif not ok:
                miss.append(m)
        rows.append(one_row(profile, n, tuple(miss), point.count("+"), negative))
    return tuple(map(min, zip(*rows)))


def strict_drop(profile, heads, original):
    n = len(heads)
    # A monotone positive slot whose boundary bit has no influence can
    # be removed by setting its tail true. The same shortcut is unsafe
    # on a negative position: independently test whether it can be removed.
    drop = sum(
        1 << j
        for j in range(int(profile == "signed"), n)
        if all(cost == original[t | 1 << j] for t, cost in enumerate(original))
    )
    if profile == "signed" and trial(profile, heads, None, "delete:" + str(drop | 1)) == original:
        drop |= 1
    return drop


def trial(profile, heads, fold, code):
    n = len(heads)
    if code.startswith("delete:"):
        mask = int(code.split(":")[1])
        left = [i for i in range(n) if not mask >> i & 1]
        return table(profile, n, [heads[i] for i in left], [[i] for i in left])
    return table(profile, n, orient(fold["heads"], code), fold["groups"])


def explore(profile, heads, fold, source_codes=()):
    n = len(heads)
    before = table(profile, n, heads, [[i] for i in range(n)])
    drop = strict_drop(profile, heads, before)
    outcomes = {}
    for code in sorted(set(POINTS) | set(source_codes) | ({"delete:" + str(drop)} if drop else set())):
        if code in POINTS:
            if profile == "signed" and any(0 in g and len(g) > 1 for g in fold["groups"]):
                outcomes[code] = {"reject": "tail-type"}
                continue
            if profile == "minones" and any(
                len(g) + len(h.replace("0", "")) > 3 for g, h in zip(fold["groups"], fold["heads"])
            ):
                outcomes[code] = {"reject": "width"}
                continue
        after = trial(profile, heads, fold, code)
        if before == after:
            outcomes[code] = {}
        else:
            t = min((i for i, a in enumerate(before) if a != after[i]), key=lambda i: (i.bit_count(), i))
            outcomes[code] = dict(reject="cost", mask=t, before=encoded(before[t]), after=encoded(after[t]))
    return drop, outcomes


def transfer(catalog):
    records = []
    for key, fold in catalog["rules"].items():
        if fold["minimum"] >= len(key.split()):
            continue
        for signs in POINTS:
            heads = orient(key.split(), signs)
            drops, variants = {}, {}
            for p in PROFILES:
                drops[p], variants[p] = explore(p, heads, fold)
            additional = {"delete:" + str(v) for v in drops.values() if v}
            for p in PROFILES:
                if additional - variants[p].keys():
                    _, variants[p] = explore(p, heads, fold, additional)
            records.append(dict(key=key, signs=signs, drops=drops, trials=variants))
    return dict(format="vcsp-transfer-1", catalog=catalog, cases=records)


def summary(records):
    """Report a trial once, even if several selector orientations pass."""

    def count(rows):
        return dict(classes=len({r["key"] for r in rows}), trials=len(rows))

    def native(r, p):
        d = r["drops"][p]
        return {code for code in POINTS if not r["trials"][p][code]} | ({"delete:" + str(d)} if d else set())

    result = {
        k: count([r for r in records if f(r)])
        for k, f in (
            ("fold", lambda r: any(not r["trials"]["minones"][o] for o in POINTS)),
            ("deletion", lambda r: r["drops"]["minones"]),
            ("either", lambda r: native(r, "minones")),
        )
    }
    result["rows"] = sum(1 << len(r["key"].split()) for r in records)
    for src, dst in permutations(PROFILES, 2):
        applicable = [r for r in records if native(r, src)]
        direct = [r for r in applicable if any(not r["trials"][dst][c] for c in native(r, src))]
        recovered = [
            r
            for r in applicable
            if not any(not r["trials"][dst][c] for c in native(r, src)) and native(r, dst)
        ]
        result[f"{src}->{dst}"] = dict(
            available=len(applicable), transferred=len(direct), resynthesized=len(recovered)
        )
    return result
