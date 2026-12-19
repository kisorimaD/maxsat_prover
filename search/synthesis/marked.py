"""Joint effects for Priority with up to two marked variables of degree five.

The base envelope uses q,A,B,C,U,V. Widths contribute D and marks E.
Every split below uses the *same* parent for both sides. A width of four
stands for the entire ray, so a long tail can hide arbitrarily many contacts.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product

from priority.derive import alternatives
from priority.generate import auxiliary
from synthesis.language import require


def induction(point):
    q, a, b, c, u, v, d, e = point
    low = q*d**2
    conservative = low*e**2
    usual = dict(auxiliary([low, a, b, c, u, v]))
    for name, checks in auxiliary([conservative, a, b, c, u, v]):
        if name == "private-0-2":
            # The first additional cleanup cannot merge two untouched
            # old positions. At most five old slots and three units.
            checks = [1/(low**2*a**5*u**3*c), usual[name][1]]
        elif name.startswith("private-0-") or name in ("cover", "binary"):
            checks = usual[name]
        yield name, checks
    yield "marks", [b/e, v/e, 1/conservative]


def lost(row, order):
    # A (4,1) pivot with a marked unit pays for that unit in addition
    # to the rare slot and an opposite occurrence of its neighbour.
    family = row["family"]
    if family == "five-rare":
        return 0 if row["drops"][1] == 2 and order.index("unit") < order.index("ordinary") else 2
    if family == "five-32":
        # At exactly one excess deletion a marked pivot uses the entire
        # excess on its own unit. Surviving fives losing a mark pay B.
        extra = sum(row["drops"])-5
        if not extra:
            return 0 if order.index("unit") < order.index("ordinary") else 2
        return 1 if extra == 1 and order[0] == "unit" else 2
    return 0


def variant(name, long=(0, 0), *, left=None, right=None, erased=None):
    return dict(part=name, long_removed=list(long), adjustments=(left or {}, right or {}), erased=erased)


def expand(row, powers, side, split):
    p = list(powers)
    if side == 0 and split["erased"] is not None:
        i, j = split["erased"]
        d = row["drops"][0]
        losses = 0 if (d, i) in ((7, 4), (8, 6), (8, 7)) else d-4
        # With one wide position at least one of the neighbours is
        # outside the disappearing triples when i=3 or 4 at drop seven.
        live = int(d == 7 and i >= 3)
        p = [-d, live-i, -1-j-live, -1, -losses, 0]
    p += [split["long_removed"][side]+p[0], -lost(row, selection()["order"])]
    for key, gain in split["adjustments"][side].items():
        p["qABCUVDE".index(key)] += gain
    return tuple(p)


def exact_five(order):
    for major, minor in product(combinations_with_replacement((2, 3, 4), 3),
                                combinations_with_replacement((2, 3, 4), 2)):
        adjustments, lost_long = [], []
        for erased, shortened in ((major, minor), (minor, major)):
            # An ambiguous new unit has a contact in an erased long
            # position. Repeated binary contacts have been excluded by
            # choosing a centre with a forced collision first.
            ambiguity = 2*erased.count(3)
            if order.index("collision") > order.index("ordinary"):
                ambiguity += erased.count(2)
            free = 0 if 4 in erased else max(0, shortened.count(2)-ambiguity)
            adjustments.append(dict(B=sum(w-2 for w in erased), E=min(free, 2)))
            lost_long.append(len(erased)-erased.count(2)+shortened.count(3))
        key = ",".join("".join(map(str, widths)) for widths in (major, minor))
        yield variant("widths="+key, lost_long, left=adjustments[0], right=adjustments[1])


@lru_cache(1)
def selection():
    """Compare all orders before fitting any coefficients.

    Only E changes. Compare one slot per affected side, identifying
    equal guarantees shared by several drop pairs. A higher exponent
    of E is better at every admissible choice of coefficients.
    """
    profiles = {}
    for order in permutations(("collision", "ordinary", "unit")):
        scores = [-lost(dict(family=f, drops=d), order)
                  for f, d in (("five-rare", [4, 2]), ("five-32", [4, 2]))]
        exact_loss = lost(dict(family="five-32", drops=[3, 2]), order)
        scores.extend(side["E"]-exact_loss for item in exact_five(order) for side in item["adjustments"])
        profiles[order] = scores
    best = list(map(max, zip(*profiles.values())))
    winners = [key for key, scores in profiles.items() if scores == best]
    require(len(winners) == 1, "no unique dominating order for the marked envelope")
    return dict(order=list(winners[0]), coordinates=len(best), trials=[
        dict(order=list(order), improved=sum(a > b for a, b in zip(best, scores)))
        for order, scores in profiles.items()])


def balanced_widths(binary):
    for i, j in product(*(range(3-k) for k in binary)):
        a, b = [2-k for k in binary]
        yield variant(f"ternaries={i},{j}", (a+j, b+i),
                      left=dict(A=a-i, B=i-a), right=dict(A=b-j, B=j-b))


def late_singleton(row, tables):
    left, right = row["drops"]
    yield variant("binary", right=dict(U=1))
    if left >= 9:
        yield variant("no-binary", (3, 0))
        return
    yield variant("three-ternaries", (3, 3))
    facts = row["effects"][0]["facts"]
    forests = alternatives(row["family"], left, right, row["observations"], 0, facts, tables)
    for i, j in sorted({(a+c, b+d) for _, a, b, c, d, _ in forests}):
        # Seven complete triples use all pairs, hence every nonprivate
        # erased slot contains at least three literals.
        long = 7 if left == 8 and i == 7 else 3
        yield variant(f"wide/lost={i},{j}", (long, 0), erased=(i, j))


def partitions(row, tables):
    """Return additional partitions only where the incidence bound changes."""
    f, pair, obs = row["family"], row["drops"], row["observations"]
    if f == "five-32" and pair == [3, 2]:
        return exact_five(selection()["order"])
    if f in ("five-singleton", "large-unit") and pair == [6, 1]:
        # At most one other disappearance, or at least two long
        # deletions and no lost counted unit. The raw envelope allows
        # five B losses and one V loss.
        return [variant("at-most-one", left=dict(B=3)),
                variant("two-long", (2, 0), left=dict(B=1, V=1)),
                variant("many-long", (3, 0), left=dict(V=1))]
    if f == "regular-22" and pair == [2, 2]:
        return balanced_widths(obs["binary"])
    if f in ("mixed-balanced", "balanced-contact", "regular-22", "regular-contact"):
        if min(pair) >= 3 and not row["effects"][0]["facts"]["unavailable"]:
            return [variant("nonunit-on-each-side", left=dict(U=1), right=dict(U=1))]
        if pair == [3, 3] and obs.get("unit"):
            return [variant("empty-unit-side-first", left=dict(A=2, B=-2, C=1))]
        if f == "mixed-balanced" and pair == [3, 3]:
            return [variant("triple-remains", right=dict(C=1))]
        if f == "mixed-balanced" and pair == [3, 2] and obs["other"] == 2:
            return [variant("binary", right=dict(U=1)), variant("both-ternary", (2, 2)),
                    variant("wide", (2, 0), left=dict(A=1, B=-1))]
        if f == "mixed-balanced" and pair[1] == 2 and pair[0] >= 4:
            return [variant("binary", right=dict(U=1)), variant("no-binary", (2, 0))]
    if f == "four-rare":
        if pair == [3, 2] and obs["binary"]:
            return [variant("all-binary", right=dict(U=2)),
                    variant("long", (1, 0), left=dict(A=1, B=-1))]
        if pair == [3, 3]:
            return [variant("no-unit", left=dict(U=1)), variant("unit", right=dict(A=1))]
        if pair == [4, 2]:
            return [variant("extra-transition", left=dict(A=1, B=-1)),
                    variant("new-unit", right=dict(U=1))]
        if pair == [5, 2]:
            cases = [variant("isolated-triple", left=dict(B=3 if obs["last"] else 1, U=1))]
            if not obs["last"]:
                cases.append(variant("four-or-survivor", right=dict(A=1, B=-1)))
            return cases
    if f == "cubic-branch" and pair == [6, 2]:
        return [variant("binary", right=dict(U=1)), variant("no-binary", (2, 2))]
    if f == "cubic-branch" and pair == [7, 2]:
        return [variant("binary", right=dict(U=1)), variant("no-binary", (2, 1))]
    if f == "singleton-branch" and pair[1] == 1 and pair[0] >= 7:
        return late_singleton(row, tables)
