"""Independent alias and rank checker of Min-Ones coupled rules."""
from fractions import Fraction
from functools import lru_cache
from itertools import product

from synthesis.language import fields, integer, require

HEADS = (2, 3, 5, 6)
REQUIREMENTS = [(1, 2, 3), (4, 5, 6), (-1, -4, 7),
                (-2, 8, 9), (-3, 10, 11), (-5, 12, 13), (-6, 14, 15)]


@lru_cache(None)
def rows():
    return [bits for bits in product((False, True), repeat=15)
            if all(any(bits[abs(x)-1] == (x > 0) for x in row) for row in REQUIREMENTS)]


def replay(tree, report):
    cfg = report.config
    mu = Fraction(7611, 10000)
    require(1/report.q < mu, "marked-pair mass too low")
    report.extra.update(mu=str(mu), rank=["free variables", "unmarked variables"], objective="hamming-budget")

    def visit(node, path, left, alias, grants):
        report.nodes += 1
        if node["kind"] == "open":
            return report.open_node(node, path)
        if node["kind"] == "inspect":
            fields(node, ["kind", "test", "children"])
            test = node["test"]
            require(left and test[0] in cfg["inspect"], "unavailable observation")
            report.inspections += 1
            if test[0] == "consequence-alias":
                require(test == ["consequence-alias"] and alias is None, "duplicate alias test")
                cases = [0, *HEADS]
            else:
                _, j, v = test
                integer(j, 0, 3)
                require(integer(v, 1, 7) in (*HEADS, 7) and v != HEADS[j], "invalid witness pair test")
                cases = [0, 1]
            require(len(node["children"]) == len(cases), "missing alias outcomes")
            prices = []
            for value, edge in zip(cases, node["children"]):
                fields(edge, ["choice", "child"])
                require(type(edge["choice"]) is int and edge["choice"] == value, "wrong alias class")
                extra = {(test[1], test[2])} if value and len(test) == 3 else set()
                prices.append(visit(edge["child"], path+[[test, value]], left-1,
                                    value if len(test) == 1 else alias, grants | extra))
            return None if None in prices else max(prices)
        fields(node, ["kind", "actions"])
        require(node["kind"] == "coupled" and "pin" in cfg["actions"], "expected coupled cover")
        actions = node["actions"]
        prices = []
        for pins, pairs in actions:
            require(type(pins) is list and 1 <= len(pins) <= cfg["limits"]["pins"]
                    and len(pins) == len(set(pins)) and all(type(x) is int and 1 <= x <= 7 for x in pins),
                    "invalid or repeated pin")
            require(7 not in pins or alias == 0 or set(pins) <= {1, 4, 7}, "consequence may alias a pin")
            require(type(pairs) is list and len(pairs) <= 1, "too many marks")
            if pairs:
                edge, = pairs
                require("mark" in cfg["actions"] and all(type(x) is int for x in edge), "illegal mark")
                j = [[8+2*i, 9+2*i] for i in range(4)].index(edge)
                require(all(x in (1, 4, HEADS[j]) or (j, x) in grants for x in pins),
                        "unproved fresh endpoint")
            # All pins consume distinct ones. The one optional strong pair
            # is disjoint from them and from every existing mark.
            prices.append(report.q**-len(pins)*mu**len(pairs))
        for bits in rows():
            if alias and bits[6] != bits[alias-1]:
                continue
            require(any(all(bits[x-1] for x in pins) and all(bits[x-1] or bits[y-1] for x, y in pairs)
                        for pins, pairs in actions), "uncovered coupled row")
        report.nodes += len(actions)
        return report.leaf(path, "coupled", sum(prices), actions=len(actions))

    return visit(tree, ["coupled"], cfg["limits"]["inspections"], None, set())
