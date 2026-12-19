"""Joint width and neighbourhood constraints for exact Priority drops.

The v2 reader has already checked the dispatcher, all preceding exclusions
and the structural lemma registry. No assumptions about the fitted point
or the identity of the most expensive rows are needed here.
"""
from itertools import product

from synthesis.language import encode, require
from verifier.v2.weighted_dispatch import allocations


def capacity(row, side):
    p = row["effects"][side]["facts"]
    options = allocations(True, p["pool"], row["drops"][side], p["s"], p["private"], None)
    return max(a+b+c+d for _, a, b, c, d, _ in options)


def cubic(row, case):
    require(row["decision"] == "decision/active", "wrong cubic path")
    caps = [capacity(row, side) for side in range(2)]
    if row["family"] == "cubic-unit":
        # A selected pivot with a unit was never redirected. Every
        # variable already has a unit by the unit-free preference.
        # The two nonunit positions have disjoint neighbour sets by
        # pair exclusion. A shortened binary creates a second unit on
        # its neighbour, so this neighbour also falls below degree three.
        demands = []
        for a, b in product((1, 2), repeat=2):  # 2 denotes the ray >= 2
            needed = [a + (b == 1), b + (a == 1)]
            require(any(n > cap for n, cap in zip(needed, caps)), "reachable cubic-unit width pair")
            demands.append([a, b, *needed])
        require(encode(case["exclusion"]) == encode(dict(capacity=caps, demands=demands)),
                "wrong cubic-unit exclusion")
        return []

    # Exact (4,3) without a unit. The redirect lemma gives two distinct
    # unit-free positive neighbours, both erased on the left. A further
    # neighbour of the rare position cannot disappear on this side.
    require(caps == [2, 2], "wrong cubic neighbour capacity")
    branches = []
    for width in range(2, 2+caps[1]):
        long = int(width >= 3)
        first, second = [list(e["powers"]) for e in case["effects"]]
        if width == 2:
            # Its sole neighbour survives, so the new unit cannot have
            # collided with an old one. All lost variables were unit-free.
            first[4] += 1
        powers = [first+[long-4], second+[long-3]]
        branches.append((row["id"]+"/rare="+str(width),
                         dict(rare_width=width, long_removed=[long, long], powers=powers)))
    return branches


def mixed(row, case):
    require(row["decision"] == "decision/mixed-singleton", "wrong mixed path")
    obs = row["observations"]
    triples = obs["triples"]
    forests = allocations(False, "mixed", 6, 4, 1, triples)
    fours = max(b+d for _, _, b, _, d, _ in forests)
    require(triples in (1, 2) and triples+fours <= 2, "wrong lost-variable capacity")
    choices = {}
    for widths in product((2, 3, 4), repeat=3):
        k = widths.count(2)
        # Right drop one admits only distinct unit-free triples at
        # binary contacts. Each such triple disappears on the left.
        if bool(k) != bool(obs["binary"]) or k > triples:
            continue
        t = widths.count(3)
        wide = sum(n >= 3 for n in widths)
        # A lost triple shares at most two positions with the centre.
        # A lost four can use at most three. Other incidences are on
        # surviving fours, which can afford only one lost occurrence.
        slots = sum(n-1 for n in widths)
        live = max(1, slots-2*triples-3*fours)
        if widths == (3, 3, 3):
            # Keep both unit compensation alternatives of the original
            # exact six-drop proof. Their maximum was verified afresh.
            left = list(case["effects"][0]["powers"])
        else:
            lost_units = 1 if k and triples == 2 else 2
            left = [-6, -triples, -1-fours, 0, -lost_units, 0]
            left[1] += live
            left[2] -= live
        powers = [left+[wide-6], [-1, 0, -1, 0, k, 0, t-1]]
        info = dict(binary=k, ternaries=t, long_removed=[wide, t], survivors=live, powers=powers)
        require(choices.setdefault((k, t), info) == info, "inconsistent width permutation")
    require(choices, "empty mixed partition")
    return [(row["id"]+f"/count={k}/ternary={t}", choices[k, t]) for k, t in sorted(choices)]


def partition(row, case):
    if row["family"] == "singleton-branch" and row["drops"] == [6, 1]:
        return mixed(row, case)
    if row["family"] in ("cubic-unit", "cubic-branch") and row["drops"] == [4, 3]:
        return cubic(row, case)
