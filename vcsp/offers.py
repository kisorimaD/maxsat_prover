"""Eliminate small blocks by their gain table on one or two public positions.

A position can be used at most once. The same projection compiles an
individual VCSP variable and rewrites subsets of a weighted matching.
No external matching solver is needed.
"""

from itertools import product

from .core import require
from .interfaces import triangle


def layouts():
    """Cover both triangles by additive singleton prices plus *one* link.

    Enumerate a nonnegative 0/1 decomposition of each extremal gain
    table using the four elementary availability tests.
    """
    profiles = ((1, 0, 1), (0, 1, 1), (0, 0, 1), (1, 1, 1))
    found = {}
    for bits in product(range(2), repeat=len(profiles)):
        values = tuple(sum(i * j for i, j in zip(bits, row)) for row in zip(*profiles))
        found.setdefault(values, bits)
    return [[list(row) for row in zip(found[z, z, 1], found[1, 0, 1], found[0, 1, 1])] for z in (0, 1)]


def representation(table, regions):
    if len(table) == 2:
        require(table[1] >= table[0], "nonmonotone unary boundary")
        return [table[1] - table[0]], 0, 0
    base, x, y, z = table
    side, factors = triangle(z - base, x - base, y - base)
    a, b, pair, either = [sum(c * v for c, v in zip(row, factors, strict=True)) for row in regions[side]]
    return [a, b], pair, either


def replace(graph, ports, table, free, regions, audit):
    """Replace a local table F by a shift, debits on other edges, and
    at most one pair edge or a fresh degree-two vertex.

    A singleton payoff for an available position is a constant minus
    the same charge on each other edge that could occupy that position.
    """
    discounts, both, either = representation(table, regions)
    shifts = dict(zip(ports, discounts, strict=True))
    produced = {}
    if both:
        produced[ports] = both
    if either:
        produced.update({tuple(sorted((v, free))): either for v in ports})
    if audit:
        require(not both or not either, "two competing link types")
        for mask, gain in enumerate(table):
            local = table[0] + sum(value for i, value in enumerate(discounts) if mask >> i & 1)
            local += both * int(mask == 3) + either * int(mask != 0)
            require(local == gain, "unequal offer table")
    output = {}
    for e, w in graph.items():
        w -= sum(shifts.get(v, 0) for v in e)
        if w > 0:
            output[e] = w
    owned = set()
    for e, w in produced.items():
        if w > output.get(e, 0):
            output[e] = w
            owned.add(e)
    return output, owned, table[0] + sum(discounts), shifts


def unroll(frames, matching):
    """Read off an optimal local completion from the actual free ports.

    Variable frames contribute positions to 'taken'. Matching frames
    restore actual edges instead. The two sets of frames are unwound
    in separate calls.
    """
    taken = set()
    values = set()
    for ports, owned, choices in reversed(frames):
        matching = matching - owned
        used = taken | {v for e in matching for v in e}
        mask = sum(1 << j for j, x in enumerate(ports) if x not in used)
        item = choices[mask]
        if isinstance(item, tuple):
            v, setting, covered = item
            if setting:
                values.add(v)
            taken.update(covered)
        else:
            matching.update(item)
    return matching, values


def project_variable(name, unit, links, prices):
    """Try both values on every subset of available positions."""
    ports = tuple(sorted(links))
    require(len(ports) == 2, "expected two nonunit positions")
    table = []
    witness = []
    for mask in range(4):

        def proposal(bit):
            used = {v for j, v in enumerate(ports) if mask >> j & 1 and bit == links[v]}
            gain = sum(prices[i] for i in used) - (0 if bit == unit[0] else unit[1])
            return gain, (name, bit, used)

        value, choice = max(map(proposal, (False, True)), key=lambda t: t[0])
        table.append(value)
        witness.append(choice)
    return ports, table, witness


def compile_formula(f, regions, audit):
    """Move one variable at a time into the matching representation."""
    links = {v: {} for v in f.variables}
    prices = {}
    units = {}
    for i, c in enumerate(f.factors):
        if len(c.args) == 1:
            (v,) = c.args
            require(abs(v) not in units, "duplicate private unit")
            units[abs(v)] = v > 0, c.cost
        else:
            prices[i] = c.cost
            for v in c.args:
                links[abs(v)][i] = v > 0
    require(set(units) == f.variables, "unit-free variable at terminal")
    base = f.offset + sum(prices.values())
    graph = {}
    frames = []
    for fresh, v in enumerate(sorted(links), len(f.factors)):
        ports, table, witness = project_variable(v, units[v], links[v], prices)
        graph, owned, shift, changes = replace(graph, ports, table, fresh, regions, audit)
        base -= shift
        for i, debit in changes.items():
            prices[i] -= debit
            require(prices[i] >= 0, "overdrawn vertex")
        frames.append((ports, owned, witness))
    return graph, base, frames


def project_edges(block, ports):
    """Enumerate all matchings of at most four incident edges."""
    options = []
    edges = list(block)
    for mask in range(1 << len(edges)):
        chosen = {e for j, e in enumerate(edges) if mask >> j & 1}
        used = {x for e in chosen for x in e}
        if len(used) == 2 * len(chosen):
            options.append((sum(block[e] for e in chosen), chosen, used))
    table = []
    witness = []
    for mask in range(1 << len(ports)):
        busy = {x for i, x in enumerate(ports) if not mask >> i & 1}
        value, choice, _ = max((t for t in options if t[2].isdisjoint(busy)), key=lambda t: t[0])
        table.append(value)
        witness.append(choice)
    return table, witness


def index(graph):
    at = {}
    for e in graph:
        for x in e:
            at.setdefault(x, set()).add(e)
    return at


def find_block(at):
    """One or two adjacent internal vertices of degree <=2. Take all
    incident edges, including any direct link between the boundary ports.
    Arity one costs no edges, arity two costs at most two.
    """
    for x, group in at.items():
        if len(group) == 1:
            return {x}, group
    for x, group in at.items():
        if len(group) != 2:
            continue
        a, b = sorted({v for e in group for v in e} - {x})
        if (a, b) in at[a]:
            return {x}, group | {(a, b)}
        for y in (a, b):
            if len(at[y]) == 2:
                return {x, y}, group | at[y]
    return None


def simplify(graph, regions, stats, audit):
    """No step increases an external degree. Each consumes an edge."""
    frames = []
    shift = 0
    while graph:
        at = index(graph)
        hit = find_block(at)
        if hit is None:
            break
        inner, take = hit
        ports = tuple(sorted({x for e in take for x in e} - inner))
        if len(ports) == 2 and ports in graph:
            take = take | {ports}
        block = {e: graph[e] for e in take}
        table, choices = project_edges(block, ports)
        frame = {e: w for e, w in graph.items() if e not in take}
        graph, owned, inc, _ = replace(frame, ports, table, min(inner), regions, audit)
        require(len(owned) < len(take), "nondecreasing matching rewrite")
        shift += inc
        frames.append((ports, owned, choices))
        stats[f"pair-project-{len(ports)}"] += 1
    return graph, shift, frames
