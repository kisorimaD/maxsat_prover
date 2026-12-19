"""Reconstruct the width, marking and packing refinements of Priority v3.5.

The only input to a case split is the verified branch of the old exhaustive
control. Neither the optimizer's selected cuts nor its partitions are inputs.
See search/MARKED.md for the incidence arguments and induction.
"""
from itertools import product

from synthesis.language import encode, fields, require
from verifier.v2.weighted_dispatch import allocations, auxiliary


def induction(point):
    q, a, b, c, u, v, d, e = point
    ordinary = (q*d*d, a, b, c, u, v)
    adjusted = (ordinary[0]*e*e, a, b, c, u, v)
    require(adjusted[0] > 1, "nonprogressing marked bound")
    conditions = dict(auxiliary(adjusted))
    # At low degree the parent contributes no marks. The first
    # cleanup after four-to-three must involve a replacement slot
    # if it merges a pair. This leaves at most five old slots, at
    # least two of which were nonunit. The tail ratio is unchanged.
    for name, checks in auxiliary(ordinary):
        if name in {"cover", "binary", "private-0-1", "private-0-2"}:
            conditions[name] = checks
    conditions["private-0-2"][0] = 1/(ordinary[0]**2 * c * (a*u)**3 * a**2)
    # A guard with no clause drop can remove one mark by 5 -> 4.
    # An ordinary counted unit earns at least as much as a mark.
    conditions["marks"] = [b/e, v/e, 1/adjusted[0]]
    return conditions.items()


def selection(witness):
    """Check all six candidate orders by rebuilding their joint E exponents."""
    fields(witness, ["order", "coordinates", "trials"])
    classes = ("ordinary", "collision", "unit")
    ranks = sorted(o for o in product(classes, repeat=3) if len(set(o)) == 3)
    widths = sorted({(tuple(sorted(r[:3])), tuple(sorted(r[3:]))) for r in product((2, 3, 4), repeat=5)})
    profiles = {}
    for ordering in ranks:
        unmarked = ordering.index("unit") < ordering.index("ordinary")
        no_pair = ordering.index("collision") < ordering.index("ordinary")
        scores = [0 if unmarked else -2, -1 if ordering[0] == "unit" else -2]
        for positive, negative in widths:
            for removed, remaining in ((positive, negative), (negative, positive)):
                possible = remaining.count(2)
                for w in removed:
                    if w > 2 or not no_pair:
                        possible -= w-1
                scores.append(max(0, min(possible, 2)) - (0 if unmarked else 2))
        profiles[ordering] = scores
    require(type(witness["order"]) is list and tuple(witness["order"]) in ranks, "unknown five preference")
    chosen = profiles[tuple(witness["order"])]
    comparisons = []
    for order, candidate in profiles.items():
        differences = [a-b for a, b in zip(chosen, candidate)]
        require(min(differences) >= 0, "a better degree-five comparison was discarded")
        comparisons.append(dict(order=list(order), improved=sum(d > 0 for d in differences)))
    require(encode(witness["trials"]) == encode(comparisons) and
            witness["coordinates"] == len(chosen), "incomplete degree-five order comparison")
    # These are precisely the facts spent below. All binary widths
    # occur first in the product and require the collision preference.
    require(chosen[:4] == [0, -1, 2, 2], "unavailable exact-five premise")


def old_marks(row):
    if row["family"] == "five-32":
        # The preferred marked pivot has one unit. If the combined
        # excess is one all drops are immediate. For each additional
        # mark lost on a surviving five, B/E <= 1 pays for it.
        left, right = row["drops"]
        return {5: 0, 6: -1}.get(left+right, -2)
    if row["family"] == "five-rare" and row["drops"][1] > 2:
        return -2
    # Above five the mark is off. At five a singleton can be chosen
    # only in the absence of marks. A nonunit rare with drop two
    # has no positive unit in addition to the two forced slots.
    return 0


def width_five():
    """Enumerate all ordered choices, then identify permutations on each side.

    A repeated shortening of the same neighbour collides. When all
    erased slots are binary, failure to earn a unit on a surviving
    four would require two equal signs of a former five, with opposite
    binary partners. That (3,2) centre is preferred and cannot have
    exact drops. In a long slot every neighbour may be ambiguous.
    """
    distinct = {}
    for widths in product((2, 3, 4), repeat=5):
        sides = (widths[:3], widths[3:])
        key = tuple(tuple(sorted(side)) for side in sides)
        bounds = []
        for erased, short in (sides, sides[::-1]):
            neighbours = sum(w-1 for w in erased)
            long = sum(w > 2 for w in erased)+sum(w == 3 for w in short)
            contacts = sum(w == 2 for w in short)
            for w in erased:
                if w > 2:
                    contacts -= w-1 if w == 3 else len(short)
            earned = max(0, min(2, contacts))
            bounds.append((long, [-len(erased), 0, neighbours, 0, 0, 0, long-len(erased), earned]))
        require(distinct.setdefault(key, bounds) == bounds, "ambiguous five permutation")
    for widths, value in sorted(distinct.items()):
        tag = "widths="+",".join("".join(map(str, side)) for side in widths)
        yield tag, [h for h, _ in value], [p for _, p in value]


def regular(binary, old):
    cases = {}
    for body in product((2, 3, 4), repeat=4):
        sides = (body[:2], body[2:])
        if [side.count(2) for side in sides] != binary:
            continue
        key = tuple(side.count(3) for side in sides)
        h, powers = [], []
        for j, side in enumerate(sides):
            other = sides[1-j]
            long = sum(w != 2 for w in side)+other.count(3)
            live = sum(w-1 for w in side)
            require(old[j][4] == other.count(2), "missing regular units")
            h.append(long)
            powers.append([-2, live, -1-live, 1, other.count(2), 0, long-2, 0])
        require(cases.setdefault(key, (h, powers)) == (h, powers), "ambiguous regular permutation")
    for (a, b), (h, powers) in sorted(cases.items()):
        yield f"ternaries={a},{b}", h, powers


def singleton_tail(d, old):
    """Three nonbinary positive slots, including at least one of width >=4."""
    forests = allocations(False, "mixed", d, 4, 1, None)
    vectors = {}
    for erased, full3, full4, live3, live4, repeated in forests:
        i, j = full3+live3, full4+live4
        require(i <= (4 if d == 7 else 7), "unsupported triple packing")
        paid = d-4
        survivors = 0
        if d == 7 and i == 4:
            # Four complete triples on six slots occupy every slot
            # twice. The wide clause has another, surviving neighbour.
            require(erased == d and repeated == 6 and j == 0, "missing double packing")
            survivors, paid = 1, 0
        elif d == 7 and i == 3:
            # At least 2+2+3 lost occurrences. A triple can use only
            # two positions of the pivot, by pair exclusion.
            require(j == 0, "additional disappearing four")
            survivors = max(0, 7-2*i)
        elif d == 8 and i >= 6:
            # Complete triples occupy 18 or 21 different pairs. At
            # most 3 or 0 of the 6 pairs incident to any position can
            # be missing. Each triple there accounts for two pairs.
            unused = 21-3*full3
            require(erased == d and full3 == i and unused in (0, 3), "missing saturated packing")
            paid = 0
        wide = 7 if i == 7 else 3
        a = [-d, survivors-i, -j-1-survivors, -1, -paid, 0, wide-d, 0]
        require(vectors.setdefault((i, j), a) == a, "ambiguous forest charge")
    for (i, j), a in sorted(vectors.items()):
        yield f"wide/lost={i},{j}", [d+a[6], 0], [a, old[1]+[-1, 0]]


def partition(row, case):
    f = row["family"]
    m, n = row["drops"]
    data = row["observations"]
    old = [e["powers"] for e in case["effects"]]
    result = []

    def put(tag, h, terms):
        result.append((row["id"]+"/"+tag, dict(part=tag, long_removed=list(h), powers=terms)))

    def charge(tag, left=(), right=(), h=(0, 0)):
        terms = []
        for base, delta, drop in zip(old, (left, right), h):
            p = list(base)+[base[0]+drop, old_marks(row)]
            for index, value in delta:
                p[index] += value
            terms.append(p)
        put(tag, h, terms)

    unit = [(4, 1)]
    move = [(1, 1), (2, -1)]
    if f == "five-32" and (m, n) == (3, 2):
        require(row["decision"] == "decision/!five-sign",
                "missing degree-five path")
        for item in width_five():
            put(*item)
    elif f in {"five-singleton", "large-unit"} and (m, n) == (6, 1):
        # The sixth slot is either immediate or unique outside the
        # guarded positive set. Two vanished neighbours need at least
        # two long slots and leave no old counted unit to lose.
        # With exactly two long positions a third disappearing
        # neighbour would avoid both binaries. Its three positions
        # would be the long pair and the exterior slot. Sharing with
        # any further loss then violates pair exclusion.
        for tag, h, erased, lost in [("at-most-one", 0, 2, 1), ("two-long", 2, 4, 0), ("many-long", 3, 5, 0)]:
            put(tag, [h, 0], [[-6, 0, -erased, 0, 0, -lost, h-6, 0], [-1, 0, 0, 0, 0, 0, -1, 0]])
    elif f == "regular-22" and (m, n) == (2, 2):
        for item in regular(data["binary"], old):
            put(*item)
    elif f in {"mixed-balanced", "balanced-contact", "regular-22", "regular-contact"}:
        if min(m, n) >= 3 and "unit" not in data:
            # Both signs occur twice, with at most one unit altogether.
            require(all(not e["facts"]["unavailable"] for e in case["effects"]), "unit already charged")
            charge("nonunit-on-each-side", unit, unit)
        elif (m, n) == (3, 3) and data.get("unit"):
            # Orient the side with an emptied unit first. All three
            # drops are immediate, with only two slots besides the unit.
            require(case["effects"][0]["facts"]["s"] == 3, "empty unit orientation")
            charge("empty-unit-side-first", move+move+[(3, 1)])
        elif f == "mixed-balanced" and (m, n) == (3, 3):
            # To lose the last triple it would have to be the sole
            # neighbour of both negative slots and touch a positive one.
            # Their union would have size <=4.
            require(old[1][3] == -1, "missing mixed flag")
            charge("triple-remains", right=[(3, 1)])
        elif f == "mixed-balanced" and n == 2 and (m >= 4 or data["other"] == 2):
            # Neither positive slot can be a unit. A binary is
            # shortened without cleanup and gives a counted unit.
            charge("binary", right=unit)
            if m == 3:
                # The sole lost triple uses at most two of five
                # occurrences when either clause has width >= 4.
                charge("both-ternary", h=(2, 2))
                charge("wide", move, h=(2, 0))
            else:
                charge("no-binary", h=(2, 0))
    elif f == "four-rare":
        if (m, n) == (3, 2) and data["binary"]:
            # All three positive binary neighbours distinct and not the
            # second fixed variable. One new unit is already in v2.
            require(case["effects"][1]["facts"]["created"] == 1, "wrong binary credit")
            charge("all-binary", right=unit*2)
            charge("long", move, h=(1, 0))
        elif (m, n) == (3, 3):
            charge("no-unit", unit)
            charge("unit", right=[(1, 1)])
        elif (m, n) == (4, 2):
            # Either a fourth live loss (or replacing a triple loss by
            # a four), or a binary yielding an ordinary counted unit.
            charge("extra-transition", move)
            charge("new-unit", right=unit)
        elif (m, n) == (5, 2):
            # If the forced triple has no other neighbour on the right,
            # only its old unit or the outside slot can lose a unit.
            # The two binary slots block an additional disappearing four.
            # With no remaining triple there cannot have been
            # another one on the three positions left by the pair.
            charge("isolated-triple", [(2, 1+2*data["last"]), *unit])
            if not data["last"]:
                charge("four-or-survivor", right=move)
    elif f == "cubic-branch" and (m, n) in ((6, 2), (7, 2)):
        forests = allocations(True, "cubic", m, 2, 0, None)
        capacity = max(a+b+c+d for _, a, b, c, d, _ in forests)
        if m == 6:
            # At one binary and one ternary, losing the rare neighbour
            # as well requires four disappearances. A previous rare
            # unit rules out all live resolutions. Four complete
            # triples occupy every position twice, impossible at the
            # binary. Hence the new right unit is a net gain.
            require(capacity == 4 and all(e == 2 or e == 6 and twice == 6
                    for e, a, b, c, d, twice in forests if a+b+c+d == 4), "wrong cubic six packing")
            # With no binary all four available neighbours are used
            # by two ternaries. Their shortening is simultaneous.
            h = (2, 2)
        else:
            # Six lost neighbours require six complete triples on
            # seven positions. Three through any positive slot would
            # need six different partners outside the two positives.
            require(capacity == 6 and all(e == 7 and a == 6
                    for e, a, b, c, d, _ in forests if a+b+c+d == 6), "wrong cubic seven packing")
            h = (2, 1)
        charge("binary", right=unit)
        charge("no-binary", h=h)
    elif f == "singleton-branch" and n == 1 and m >= 7:
        charge("binary", right=unit)
        if m < 9:
            charge("three-ternaries", h=(3, 3))
            for item in singleton_tail(m, old):
                put(*item)
        else:
            charge("no-binary", h=(3, 0))
    return result or None
