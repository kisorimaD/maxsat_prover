"""Derive local mass ratios from slot budgets and survival information."""
from fractions import Fraction
from itertools import product
from functools import lru_cache


def cases(family):
    # Nine stands for the entire final ray. Signs are interchangeable
    # only for regular/ balanced contact and unit-centred cubic branches.
    minima = {"large": (3, 2), "large-rare": (4, 2), "large-unit": (6, 1),
              "five-32": (3, 2), "five-rare": (4, 2), "five-singleton": (5, 1),
              "regular-22": (2, 2), "regular-contact": (3, 2),
              "four-rare": (3, 2), "mixed-balanced": (3, 2), "balanced-contact": (3, 2),
              "singleton-branch": (5, 1), "cubic-branch": (4, 2), "cubic-unit": (4, 3)}
    a, b = minima[family]
    for l, r in product(range(a, 10), range(b, 10)):
        if family in ("regular-22", "regular-contact", "balanced-contact", "cubic-unit") and l < r:
            continue
        if (family, l, r) in (("large", 3, 2), ("cubic-branch", 4, 2)):
            continue
        variants = [{}]
        if family == "regular-22" and l == 2:
            variants = [dict(binary=[i, j]) for i in range(3) for j in range(i, 3) if i+j < 4]
        elif family.startswith("regular") and r == 2:
            variants = [dict(unit=u) for u in range(2)]
        elif family == "five-singleton" and (l, r) == (5, 1):
            variants = [dict(binary=k) for k in range(5)]
        elif family == "four-rare" and r == 2:
            if l == 3:
                variants = [dict(binary=k) for k in range(2)]
            if l >= 5:
                variants = [dict(last=flag) for flag in range(2)]
        elif family in ("mixed-balanced", "balanced-contact"):
            if (l, r) == (3, 3) or (r == 2 and (l == 4 or family == "balanced-contact" and l > 4)):
                variants = [dict(unit=u) for u in range(2)]
            if (l, r) == (3, 2) and family == "mixed-balanced":
                variants = [dict(other=k) for k in (1, 2)]
        elif family == "singleton-branch" and r == 1:
            if l == 5:
                variants = [dict(binary=k) for k in range(2)]
            if l == 6:
                variants = [dict(binary=k, triples=t) for k in range(2) for t in (1, 2)]
        for variant in variants:
            yield l, r, variant


def resources(f, l, r, obs, side, widths):
    """Mark unavailable unit slots and reserve the pivot's private unit.
    'moves' counts surviving 4->3 transitions, or lost occurrences at Δ=5.
    """
    d = (l, r)[side]
    u = obs.get("unit", 0)
    k = obs.get("binary", 0)
    high = f.startswith(("large", "five"))
    cubic = f.startswith("cubic")
    regular = f.startswith("regular")
    pool = "free"
    fixed = [int(cubic), int(not high and not cubic)]
    s, marked, reserved = 2, 0, 0
    moves = units = 0
    flag = 0 if high or regular or (cubic and d < 7) else -1
    if high:
        if f.endswith(("unit", "singleton")):
            s = (5, 1)[side]
            reserved = 1
            if (l, r) == (5, 1):
                pool = "survive"
                moves, units = (0, k) if side else (2 * 4 - k, 0)
        else:
            rare = f.endswith("rare")
            s = (3 + int(rare), 2)[side]
            if rare and side:
                fixed[0] = 1
            if (l, r) == (3, 2):
                pool, moves = "survive", d
        marked = s - int(side and f.endswith("rare"))
    elif regular:
        pool = "regular"
        if r == 2:
            if l == 2:
                marked, moves, units = 2, 4 - k[side], k[1-side]
            else:
                reserved = u
                s = 2 if side else 2 + u
                marked = s - u
                if side or l == 3:
                    moves = 2-u if side else 1+u
            flag = int(moves > 0)
    elif cubic:
        s = 2 if not side or f == "cubic-unit" else 1
        marked = 1 if f == "cubic-unit" else s
        pool = "cubic" if s == 2 else "free"
        if f == "cubic-branch":
            if (l, r) == (4, 3):
                marked = d
            if r == 2 and l in (5, 6):
                if l == 5:
                    if not side:
                        pool = "redirect"
                    units = 2 if side else 0
                    marked = d
                else:
                    marked = d if side else s + 1
    elif f == "singleton-branch":
        s = (4, 1)[side]
        marked, reserved = s, 1
        if side:
            if r == 1:
                units = k
                flag = 0
        else:
            pool = "mixed"
            if r == 1 and l == 5:
                moves = min(g for g, b, old, refund, count in widths if b == k)
                marked = d
                flag = 0
            if r == 1 and l == 6:
                t = obs["triples"]
                moves = 1 if k else (2 if t == 2 else 1)
                flag = 0
                # With no binary and t=1, split again on the number of survivors.
                if k:
                    marked += t-1
    elif f == "four-rare":
        if side:
            fixed[0] = 1
            marked = 1
            if r == 2 and not obs.get("last"):
                flag = 0
                if l <= 4:
                    moves = 1
                units = k
        else:
            s = 3
            marked = 3 if r == 2 else 2
            pool = "positive"
            if l == 3:
                moves = (3 if k else 6) if r == 2 else 2
            if l == 4 and r == 2:
                moves = 1
                marked = 2
            if obs.get("last"):
                pool = "last"
    else:
        contact = f == "balanced-contact"
        if (l, r) == (3, 3):
            if u:
                reserved = 1
                s = 2 if side else 3
                marked = s - 1
            else:
                marked = 2
                if contact:
                    pool, flag = "regular", 0
                elif not side:
                    moves = 1
        if r == 2:
            reserved = u
            s = 2 if side else 2 + u
            if side:
                moves = 2 - u if l <= 4 or contact else 1
                marked = 2 if contact or l == 3 else 1
                if contact and u:
                    marked, units = 1, 1  # The surviving singleton compensates the pivot unit.
                if obs.get("other") == 1:
                    units = 2
            else:
                marked = 2
                if l == 3:
                    if contact:
                        pool, moves, marked = "survive", 3, 3
                    else:
                        moves = obs["other"]
                        marked += int(moves == 1)
    if moves and not regular and not high:
        flag = 0
    return dict(s=s, unavailable=list(range(min(s, marked))), credit=max(0, marked-s),
                private=reserved, fixed=fixed, pool=pool,
                moves=moves, created=units, flag=flag)


def alternatives(f, l, r, obs, side, fact, tables):
    d = (l, r)[side]
    pool = fact["pool"]
    for e in range(fact["s"], d+1):
        n = e - fact["private"]
        shape = pool if pool in ("mixed", "cubic") else "free"
        if (shape, n) in tables:
            shapes = tables[shape, n]
        else:
            # At large e use the injection. In a mixed component the
            # pivot has degree FOUR. A triple may use two of its three
            # positive slots (their union still has size five). In
            # particular seven triples fit on seven slots.
            shapes = [(i, n-i, 7 if shape == "mixed" and n == i == 7 else 0, 1)
                      for i in range(n+1)]
        for a, b, repeated, _ in shapes:
            if pool in ("positive", "last") and e == 3 and a+b:
                continue
            if pool == "regular" and a and n <= 6:
                continue
            if pool == "mixed" and n == 3 and a+b:
                continue
            if pool == "survive" and a+b:
                continue
            if f.startswith("cubic") and b and n <= 7 and (shape, n) in tables:
                continue
            # Unit cancellation spends a join but resolves no variable.
            joins = 0 if pool == "survive" else d-e
            for z in range(joins+1):
                i, j = a+z, b+joins-z
                if pool == "regular" and i or pool == "redirect" and i+j > 2:
                    continue
                if pool == "last" and i > 1:
                    continue
                if f.startswith("cubic") and j:
                    continue
                if pool == "mixed" and obs.get("triples") and obs["triples"] != i:
                    continue
                if pool == "mixed" and i == 0:
                    continue
                yield [e, a, b, z, joins-z, repeated]


def exponent(f, l, r, obs, side, fact, witness):
    d = (l, r)[side]
    e, a, b, z, w, repeated = witness
    i, j = a+z, b+w
    gain = fact["moves"]
    lost = d - len(fact["unavailable"]) - fact["credit"]
    if fact["pool"] == "mixed" and d == e == 8 and a == 7:
        # All 21 pairs are used. Every nonprivate slot contains three
        # variables, the private unit is uncounted and no live joins remain.
        lost = 0
    if fact["pool"] == "mixed" and r == 1:
        if l == 6 and not obs["binary"]:
            # Partition further by whether the surviving occurrences attain
            # the exceptional minimum. The generic alternative pays both units.
            gain = max(gain, 6 - 2*i - 3*j)
            if obs.get("extra"):
                gain = max(gain, i + 1)
            elif gain == i:
                lost -= i
        if l == 7 and repeated == e-1 and e == d:
            lost = 0
    i += fact["fixed"][0]
    j += fact["fixed"][1]
    units = fact["created"] - lost
    if f.startswith(("large", "five")):
        return [-d, 0, gain - 2*i-j, 0, 0, units]
    return [-d, gain-i, -j-gain, fact["flag"], units, 0]


@lru_cache(4096)
def mass(bases, powers):
    value = Fraction(1)
    for x, p in zip(bases, powers):
        value *= x**p
    return value


def bound(f, l, r, obs, side, tables, bases):
    fact = resources(f, l, r, obs, side, tables["widths", 3])
    options = []
    for witness in alternatives(f, l, r, obs, side, fact, tables):
        for extra in range(2 if f == "singleton-branch" and (l, r) == (6, 1) and not side and not obs["binary"] else 1):
            powers = exponent(f, l, r, dict(obs, extra=extra), side, fact, witness)
            options.append((mass(tuple(bases), tuple(powers)), powers, witness, extra))
    cost, powers, witness, extra = max(options)
    return dict(facts=fact, forest=witness, extra=extra, powers=powers), cost
