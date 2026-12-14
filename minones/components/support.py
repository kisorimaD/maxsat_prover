# Adapted from weighted_maxsat_np/minones for the components profile.
from collections import defaultdict
from itertools import combinations, product

from ..solve import require


def pair_support(rows, U, k, r, stats, *, star=None):
    """Keep heads of all triggered pairs for some branch, assuming <=k distinct hits."""
    if r < 2:
        raise ValueError("r must be >= 2")
    h = star or r * r * (1 + (len(U) + max(k, 1) - 1) // max(k, 1))
    if h <= r:
        raise ValueError("star must exceed r")
    rows = tuple(sorted(set((tuple(sorted(body)), z) for body, z in rows if U.issuperset(body))))
    n = len(U)

    def visit(D, kept, rich, rare):
        # Stars have distinct partners as well as distinct heads.
        by = defaultdict(list)
        for (u, v), z in D:
            by[u].append((v, z))
            by[v].append((u, z))
        cover = set()
        for u in sorted(by):
            partners, heads = set(), set()
            for v, z in by[u]:
                if v not in partners and z not in heads:
                    partners.add(v)
                    heads.add(z)
                    if len(heads) == h:
                        break
            if len(heads) < h:
                cover.update(heads)
                continue
            stats["star-absent"] += 1
            yield from visit([(pair, z) for pair, z in D if u not in pair], kept, rich, rare)
            if rich < k // r:
                stats["star-many"] += 1
                yield from visit(
                    [(pair, z) for pair, z in D if z not in heads], kept | heads, rich + 1, rare
                )
            if rare < n // (h - r + 1):
                for size in range(r):
                    for present in combinations(sorted(partners), size):
                        absent = partners.difference(present)
                        stats["star-few"] += 1
                        yield from visit(
                            [(pair, z) for pair, z in D if absent.isdisjoint(pair)], kept, rich, rare + 1
                        )
            return
        # For each center, at most h-1 different partners are still needed.
        groups = defaultdict(set)
        for pair, z in D:
            if z not in cover:
                groups[pair].add(z)
        require(len(groups) <= n * h)
        pairs = sorted(groups)

        def finish(i, out, paid):
            while i < len(pairs):
                heads = groups[pairs[i]] - out
                i += 1
                if len(heads) < r:
                    out = out | heads
                    continue
                stats["pair-absent"] += 1
                yield from finish(i, out, paid)
                if paid + len(heads) <= k:
                    stats["pair-present"] += 1
                    yield from finish(i, out | heads, paid + len(heads))
                return
            require(len(out) <= h * (k // r) + h * n * (1 + r) + k)
            stats["supports"] += 1
            yield frozenset(out)

        yield from finish(0, kept | cover, 0)

    yield from visit(rows, set(), 0, 0)


def implications(formula):
    """0 is the permanently true extra root of all positive unit and binary clauses."""
    rules = []
    for c in formula:
        body = tuple(-x for x in c if x < 0) or (0,)
        heads = tuple(x for x in c if x > 0)
        if 1 <= len(heads) <= 2:
            rules.append((body, heads))
    return tuple(rules)


def unary_ports(rows, k, r, stats):
    """A small list of ports hitting every head of each live unary premise."""
    by = defaultdict(list)
    for (x,), head in rows:
        by[x].append(head)

    def visit(disabled, occupied, counted):
        cover = set(occupied)
        for x in sorted(by):
            if x in disabled:
                continue
            batch = set()
            count = 0
            for edge in by[x]:
                if occupied.isdisjoint(edge) and batch.isdisjoint(edge):
                    batch.update(edge)
                    count += 1
                if count == r:
                    if x:
                        stats["guard-off"] += 1
                        yield from visit(disabled | {x}, occupied, counted)
                    if counted < k // r:
                        stats["guard-many"] += 1
                        yield from visit(disabled, occupied | batch, counted + 1)
                    return
            cover.update(batch)
        yield frozenset(cover)

    yield from visit(frozenset(), frozenset(), 0)


def advance(rows, U, k, r, stats, star=None):
    """Replace every active head by its part on the enlarged candidate set."""
    here = [(body, head) for body, head in rows if U.issuperset(body)]
    unary = [row for row in here if len(row[0]) == 1]
    joins = [(body, head[0]) for body, head in here if len(body) == 2]
    for ports in unary_ports(unary, k, r, stats):
        requests = list(joins)
        for (x,), head in unary:
            if len(head) == 2 and len(ports.intersection(head)) == 1:
                y, z = head if head[0] in ports else head[::-1]
                requests.append(((x, -y), z))
        names = U | {-v for v in ports}
        for extra in pair_support(requests, names, k, r, stats, star=star):
            V = U | ports | extra
            smaller = [(body, tuple(v for v in head if v in V)) for body, head in here]
            yield V, tuple((body, head) for body, head in smaller if head)


def prepare(formula, J, k, L, r, stats, star=None):
    """Expose L steps of reachable heads. All original negative tests remain for SAT."""

    def stage(U, rules, done, t):
        if not t or not rules:
            stats["prepared"] += 1
            yield U - {0}, done + rules
            return
        rest = tuple(row for row in rules if not U.issuperset(row[0]))
        if len(rest) == len(rules):
            stats["prepared"] += 1
            yield U - {0}, done + rest
            return
        params = r if isinstance(r, int) else r[L - t]
        for V, now in advance(rules, U, k, params, stats, star):
            yield from stage(V, rest, done + now, t - 1)

    yield from stage(J | {0}, implications(formula), (), L)


def launches(blocks, D, width=None, *, packet_rule):
    """Enumerate local costs first. All complete words have nonnegative remaining budget."""
    if width is None:
        width = max(1, (max(1, D).bit_length() - 1) // 10)
    if width < 1:
        raise ValueError("invalid packet width")
    groups = [blocks[i : i + width] for i in range(0, len(blocks), width)]
    choices = [packet_rule(tuple(name for name, ids in group)) for group in groups]

    def allocate(j, cap, code):
        if j == len(groups):
            for groups_words in product(*code):
                on, off = set(), set()
                for group, words in zip(groups, groups_words):
                    for (name, ids), word in zip(group, words):
                        on.update(i for i, s in zip(ids, word) if s == "+")
                        off.update(i for i, s in zip(ids, word) if s == "-")
                yield frozenset(on), frozenset(off), cap
            return
        for need, rows in choices[j]:
            if need <= cap:
                yield from allocate(j + 1, cap - need, code + [rows])

    yield from allocate(0, D, [])


def closures(rules, J, yes, no, cap, k, stats):
    """Only exterior binary choices consume bits. Mixed heads use negative pins."""
    allowed = [
        (body, tuple(x for x in head if x not in J))
        for body, head in rules
        if set(head) & J <= no and not J.issuperset(head)
    ]

    def visit(T, left):
        if len(T) > k + 1:
            return
        for body, head in allowed:
            if T.issuperset(body) and T.isdisjoint(head):
                if left < int(len(head) == 2):
                    return
                stats["binary" if len(head) == 2 else "forced"] += 1
                for x in head:
                    yield from visit(T | {x}, left - int(len(head) == 2))
                return
        yield T - {0}

    yield from visit(yes | {0}, cap)
