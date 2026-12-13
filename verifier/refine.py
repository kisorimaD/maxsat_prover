"""Independent coverage derivation for inspections in the (2,2) family."""

from dataclasses import replace
from itertools import combinations

from .formula import Clause, Formula, is_id, require_fields


def expected_children(formula, clause_id):
    clauses = formula.clauses
    if not is_id(clause_id):
        raise ValueError("invalid inspection clause ID")
    eligible = [i for i, c in enumerate(clauses) if c.tails]
    seen = set()
    for i in eligible:
        tails = clauses[i].tails
        if len(tails) != 1 or tails[0][1] != "any" or tails[0][0] in seen:
            raise ValueError("inspection requires clause-local arbitrary tails")
        seen.add(tails[0][0])
    selected = next((i for i in eligible if clauses[i].id == clause_id), None)
    if selected is None:
        raise ValueError("inspection clause has no opaque tail")

    # An empty tail removes no clause, and no new occurrence is introduced.
    empty = list(clauses)
    empty[selected] = replace(clauses[selected], tails=())
    yield ("empty",), Formula(formula.next_id, tuple(empty))

    # Otherwise pick a literal from the nonempty tail and call it +variable.
    # The strict dispatcher cases are absent, so these are the only oriented
    # input degrees for any neighbour. Inspection is before any transformation.
    eligible.remove(selected)
    variable = 1 + max(abs(lit) for c in clauses for lit in c.literals)
    for pos_degree, neg_degree in ((1, 2), (2, 1), (2, 2)):
        for npos in range(pos_degree):
            for pos in combinations(eligible, npos):
                available = [i for i in eligible if i not in pos]
                for nneg in range(neg_degree + 1):
                    for neg in combinations(available, nneg):
                        roles = tuple(1 if i == selected or i in pos else -1 if i in neg else 0
                                      for i in range(len(clauses)))
                        current = [replace(c, literals=tuple(sorted(c.literals + (role * variable,))))
                                   if role else c for c, role in zip(clauses, roles)]
                        new_id = formula.next_id
                        # Allocate a fresh clause instance, tail and weight per missing occurrence.
                        fresh_literals = ([variable] * (pos_degree - 1 - npos) +
                                          [-variable] * (neg_degree - nneg))
                        for literal in fresh_literals:
                            current.append(Clause(new_id, (literal,), ((new_id, "any"),), ("input", new_id)))
                            new_id += 1
                        yield (pos_degree, neg_degree, roles), Formula(new_id, tuple(current))


def choice_key(choice):
    if choice == "empty":
        return ("empty",)
    require_fields(choice, {"degrees", "placements"}, "inspection choice")
    degrees, roles = choice["degrees"], choice["placements"]
    if (not isinstance(degrees, list) or len(degrees) != 2 or not all(is_id(d) for d in degrees) or
            not isinstance(roles, list) or not all(type(role) is int and -1 <= role <= 1 for role in roles)):
        raise ValueError("invalid inspection placement or degrees")
    return (*degrees, tuple(roles))
