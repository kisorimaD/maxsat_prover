"""Constructive identities, valid for every positive weight and tail valuation.

An explicit variable is closed: it occurs only where shown, never inside an
opaque tail or outside the local formula. Transformations preserve this contract.
"""

from collections import defaultdict
from itertools import product

from .formula import Clause, Formula, is_id, is_literal


def add(terms):
    terms = [term for term in terms if term != 0]
    if all(type(term) is int for term in terms):
        return sum(terms)
    return terms[0] if len(terms) == 1 else ("sum", *terms)


def extremum(op, a, b):
    if type(a) is int and type(b) is int:
        return (min if op == "min" else max)(a, b)
    return (op, a, b)


def occurrences(formula):
    result = defaultdict(list)
    for clause in formula.clauses:
        for lit in clause.literals:
            result[lit].append(clause)
    return result


def substitute(formula, images):
    """A Boolean image is constant; a signed integer image is a literal."""
    offset, kept = [], []
    for clause in formula.clauses:
        if clause.weight == 0:
            continue
        literals = set()
        for lit in clause.literals:
            image = images.get(abs(lit), abs(lit))
            if type(image) is bool:
                if image == (lit > 0):
                    offset.append(clause.weight)
                    break
            else:
                lit_image = image if lit > 0 else -image
                if -lit_image in literals:
                    offset.append(clause.weight)
                    break
                literals.add(lit_image)
        else:
            # Becoming tail-only says nothing about a clause's truth value.
            if literals or clause.tails:
                kept.append(Clause(clause.id, tuple(sorted(literals)), clause.tails, clause.weight))
    return Formula(formula.next_id, tuple(kept)), add(offset)


def assign(formula, truths):
    return substitute(formula, {abs(lit): lit > 0 for lit in truths})


def resolve11(formula, pivot, a, b):
    # With both tails false, OPT over the pivot is max(a,b); otherwise a+b.
    remaining = tuple(c for c in formula.clauses if c.id not in (a.id, b.id))
    literals = tuple(lit for lit in a.literals + b.literals if abs(lit) != pivot)
    tails = tuple(sorted(set(a.tails) | set(b.tails)))
    joined = Clause(formula.next_id, literals, tails, extremum("min", a.weight, b.weight))
    residual, offset = substitute(Formula(formula.next_id + 1, remaining + (joined,)), {})
    return residual, add([extremum("max", a.weight, b.weight), offset])


def group_images(ids, rows):
    """Recover a product of signed representative variables from its rows."""
    bits = [tuple(bool(row & (1 << j)) for row in rows) for j in range(len(ids))]
    images, representatives = {}, {}
    for variable, column in zip(ids, bits):
        if all(value == column[0] for value in column):
            images[variable] = column[0]
        elif column in representatives:
            images[variable] = representatives[column]
        elif (inverse := tuple(not value for value in column)) in representatives:
            images[variable] = -representatives[inverse]
        else:
            representatives[column] = images[variable] = variable
    projections = set(zip(*representatives)) if representatives else {()}
    if projections != set(product((False, True), repeat=len(representatives))):
        raise ValueError("group rows are not a full product of signed representatives")
    return images


def check_cover(formula, ids, covered):
    # A monotone inclusion witness suffices for ALL positive weights: clauses
    # outside the guaranteed sets have the same residual for the two rows.
    guaranteed = []
    for row in range(1 << len(ids)):
        truths = {v if row & (1 << j) else -v for j, v in enumerate(ids)}
        guaranteed.append({c.id for c in formula.clauses if truths.intersection(c.literals)})
    for row, satisfied in enumerate(guaranteed):
        if not any(satisfied <= guaranteed[other] for other in covered):
            raise ValueError(f"cover misses undominated row {row}")


def transitions(kind, node, formula):
    if kind == "normalize":
        return [substitute(formula, {})]
    # The transformations that inspect occurrences use normalized input.
    if substitute(formula, {}) != (formula, 0):
        raise ValueError("weighted rule requires a normalized formula")
    occ = occurrences(formula)
    if kind == "cover":
        ids = node["variables"]
        if (not isinstance(ids, list) or not 1 <= len(ids) <= 4 or
                not all(is_id(v) and (v in occ or -v in occ) for v in ids) or
                len(set(ids)) != len(ids)):
            raise ValueError("invalid substitution variables")
        transitions, covered = [], set()
        for alt in node["alternatives"]:
            rows = alt["rows"]
            if (not isinstance(rows, list) or not rows or
                    not all(type(r) is int and 0 <= r < 1 << len(ids) for r in rows) or
                    len(set(rows)) != len(rows)):
                raise ValueError("invalid substitution rows")
            transitions.append(substitute(formula, group_images(ids, rows)))
            covered.update(rows)
        check_cover(formula, ids, covered)
        return transitions

    pivot = node["pivot"]
    if not is_literal(pivot) or (pivot not in occ and -pivot not in occ):
        raise ValueError("invalid weighted pivot")
    pos, neg = occ.get(pivot, []), occ.get(-pivot, [])
    if kind == "pure":
        if not pos or neg:
            raise ValueError("pivot is not pure")
        return [assign(formula, [pivot])]
    if kind == "resolve11":
        if pivot < 0 or len(pos) != 1 or len(neg) != 1:
            raise ValueError("weighted resolution requires a positive (1,1) pivot")
        return [resolve11(formula, pivot, pos[0], neg[0])]
    if kind == "branch":
        return [assign(formula, [pivot]), assign(formula, [-pivot])]
    if kind == "minority":
        if len(neg) != 1 or not pos:
            raise ValueError("minority branch requires a unique opposite occurrence")
        # If any explicit literal in D is true, flipping the pivot retains
        # satisfaction of the unique opposite clause and can only help.
        # The right branch sets explicit D false and leaves opaque D intact.
        return [assign(formula, [pivot]), assign(formula, [-pivot] + [
            -lit for lit in neg[0].literals if lit != -pivot])]
    raise ValueError(f"unsupported transition {kind!r}")
