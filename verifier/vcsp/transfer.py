"""Replay all pair transfers directly from literal truth values.

The checker builds residual clauses for the target profile. No knowledge
of the search algorithm's bitset representation or cache is required.
"""

from functools import lru_cache
from itertools import product

from vcsp.core import INF, PROFILES, encoded, fields, integer, require
from verifier.v2.fold import check_catalog, decode

SIGNS = ("--", "-+", "+-", "++")


def orient(words, axes):
    return [tuple(x if axes[abs(x) - 1] == "+" else -x for x in decode(h, 1)) for h in words]


@lru_cache(maxsize=16384)
def values(profile, n, rows):
    """For soft OR the zero entries also determine all minimal supports."""
    table = [INF] * (1 << n)
    for x, y in product((1, -1), (2, -2)):
        paid = int(x > 0) + int(y > 0) if profile == "minones" else 0
        residual = []
        for body, tails in rows:
            negative = profile == "signed" and 0 in tails
            if x in body or y in body:
                paid += 2 * negative
            else:
                residual.append((negative, sum(1 << i for i in tails)))
        for t in range(1 << n):
            v = paid
            for negative, mask in residual:
                if negative:
                    if mask & t:
                        v += 2
                elif not mask & t:
                    if profile == "minones":
                        v = INF
                        break
                    v += 1
            if v < table[t]:
                table[t] = v
    return tuple(table)


def replay(doc):
    fields(doc, "format", "catalog", "cases")
    require(doc["format"] == "vcsp-transfer-1", "unknown transfer format")
    rules = doc["catalog"]["rules"]
    check_catalog(doc["catalog"])
    remaining = {(key, s) for key, r in rules.items() if r["minimum"] < len(key.split()) for s in SIGNS}
    require(type(doc["cases"]) is list, "expected case list")
    checks = count = 0
    for case in doc["cases"]:
        fields(case, "key", "signs", "drops", "trials")
        k, s = case["key"], case["signs"]
        require((k, s) in remaining, "duplicate or unknown orientation")
        remaining.remove((k, s))
        rule = rules[k]
        source = tuple((h, (i,)) for i, h in enumerate(orient(k.split(), s)))
        n = len(source)
        count += 1 << n
        fields(case["drops"], *PROFILES)
        fields(case["trials"], *PROFILES)
        scripts = set(SIGNS) | {"delete:" + str(d) for d in case["drops"].values() if d}
        for p in PROFILES:
            before = values(p, n, source)
            # A positive argument is deletable iff changing the tail
            # never matters. For the sole negative slot test actual erasure.
            unused = {i for i in range(n) if all(before[j] == before[j ^ (1 << i)] for j in range(1 << n))}
            if p == "signed":
                unused.discard(0)
                if values(p, n, source[1:]) == before:
                    unused.add(0)
            require(integer(case["drops"][p]) == sum(1 << i for i in unused), "wrong redundant set")
            fields(case["trials"][p], *scripts)
            for op, report in case["trials"][p].items():
                checks += 1
                if op in SIGNS:
                    out = tuple((h, tuple(g)) for h, g in zip(orient(rule["heads"], op), rule["groups"]))
                else:
                    drop = int(op[7:])
                    out = tuple(row for i, row in enumerate(source) if not drop >> i & 1)
                if p == "signed" and any(0 in g and len(g) > 1 for _, g in out):
                    require(report == {"reject": "tail-type"}, "invalid AND/OR merge")
                    continue
                if p == "minones" and any(len(h) + len(g) > 3 for h, g in out):
                    require(report == {"reject": "width"}, "illegal width")
                    continue
                after = values(p, n, out)
                if before == after:
                    # For weighted transfers each slot is used at most
                    # once and a grouped penalty is the minimum over
                    # its members. The zero set gives the antichain.
                    require(report == {}, "false transfer rejection")
                else:
                    t = min(
                        (i for i, v in enumerate(before) if v != after[i]), key=lambda i: (i.bit_count(), i)
                    )
                    require(
                        report
                        == dict(reject="cost", mask=t, before=encoded(before[t]), after=encoded(after[t]))
                        and type(report["mask"]) is int
                        and all(type(report[v]) in (int, type(None)) for v in ("before", "after")),
                        "incorrect or nonminimal witness",
                    )
    require(not remaining, "missing orientation")
    return dict(status="verified", scope="pair-transfer", rows=count, comparisons=checks)
