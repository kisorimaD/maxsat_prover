"""Independent checker for the weighted dispatcher profiles."""

from fractions import Fraction
from itertools import product

from .formula import input_formula, is_id, is_literal, parse_formula, parse_weight, require_fields
from .refine import choice_key, expected_children
from .semantic import assign, check_cover, group_images, occurrences, resolve11, substitute

FORMAT = "weighted-maxsat-local-proof-v1"
PROFILE = "sqrt2-priority-v1"
REFINED_PROFILE = "bounded-degree-refinement-v1"
PROFILES = (PROFILE, REFINED_PROFILE)


def cases():
    yield ("balanced22",), input_formula([(1,), (1,), (-1,), (-1,)])
    for placement in product((-1, 0, 1), repeat=2):
        pivot_clauses = [(1, 2 * role) if role else (1,) for role in placement]
        for positive in (1, 2):
            # y occurs positively in the rare x clause; all other y occurrences
            # are in either positive x clause or in new, distinct instances.
            extra_positive = positive - 1 - placement.count(1)
            extra_negative = 3 - positive - placement.count(-1)
            if min(extra_positive, extra_negative) >= 0:
                yield ("minority21", positive, placement), input_formula(
                    pivot_clauses + [(-1, 2)] + [(2,)] * extra_positive + [(-2,)] * extra_negative)


def parse_target(target):
    if target == "sqrt2":
        return "sqrt2"
    require_fields(target, {"numerator", "denominator"}, "weighted target")
    n, d = target["numerator"], target["denominator"]
    if not (is_id(n) and is_id(d) and n > d):
        raise ValueError("weighted target must be sqrt2 or a rational greater than one")
    return Fraction(n, d)


def less(left, right):
    a, b = (x - y for x, y in zip(left, right))
    if not a:
        return b < 0
    if not b or (a < 0) == (b < 0):
        return a < 0
    return a * a > 2 * b * b if a < 0 else a * a < 2 * b * b


class WeightedChecker:

    def __init__(self, target, profile=PROFILE):
        self.target = target
        self.profile = profile
        self.inspections = 0
        self.assumptions = []
        self.nodes = 0
        self.vectors = {}
        self.max_weight = (Fraction(0), Fraction(0))

    def weight(self, vector):
        if self.target == "sqrt2":
            return (sum(Fraction(1, 2 ** (d // 2)) for d in vector if d % 2 == 0),
                    sum(Fraction(1, 2 ** ((d + 1) // 2)) for d in vector if d % 2 == 1))
        return sum(self.target ** -d for d in vector), Fraction(0)

    def check_bound(self, key, vector):
        if not vector or min(vector) <= 0:
            raise ValueError(f"{key}: all recursive calls must decrease m: {vector}")
        cost = self.weight(vector)
        if less((1, 0), cost):
            raise ValueError(f"{key}: branching vector {vector} violates q={self.target}")
        if less(self.max_weight, cost):
            self.max_weight = cost
        self.vectors[key] = vector

    def coverage(self, node, expected, key, depth=0):
        if not isinstance(node, dict):
            raise ValueError("weighted coverage node must be an object")
        kind = node.get("kind")
        if kind == "strategy":
            require_fields(node, {"kind", "proof"}, kind)
            self.check_bound(key, self.strategy(node["proof"], expected))
            return
        if kind != "inspect" or depth >= 3:
            raise ValueError("expected a bounded inspection or strategy")
        require_fields(node, {"kind", "clause", "children"}, kind)
        self.inspections += 1
        self.nodes += 1
        remaining = dict(expected_children(expected, node["clause"]))
        if not isinstance(node["children"], list):
            raise ValueError("inspection children must be a list")
        for child in node["children"]:
            require_fields(child, {"choice", "coverage"}, "inspection child")
            choice = choice_key(child["choice"])
            if choice not in remaining:
                raise ValueError(f"unexpected or duplicate inspection choice {choice}")
            self.coverage(child["coverage"], remaining.pop(choice), key + (choice,), depth + 1)
        if remaining:
            raise ValueError(f"missing inspection choices: {len(remaining)}")

    def strategy(self, node, expected):
        self.nodes += 1
        if not isinstance(node, dict):
            raise ValueError("weighted proof node must be an object")
        kind = node.get("kind")
        fields = {"kind", "formula"}
        if kind == "call":
            require_fields(node, fields, kind)
        elif kind == "cover":
            require_fields(node, fields | {"variables", "alternatives"}, kind)
        elif kind in ("pure", "resolve11", "branch", "minority"):
            require_fields(node, fields | {"pivot", "alternatives"}, kind)
        elif kind == "normalize":
            require_fields(node, fields | {"alternatives"}, kind)
        else:
            raise ValueError(f"unsupported weighted rule {kind!r}; no imported lemmas")
        formula = parse_formula(node["formula"])
        if formula != expected:
            raise ValueError("weighted snapshot differs from the expected formula (IDs, weights or tails)")
        if kind == "call":
            return (0,)
        alternatives = node["alternatives"]
        if not isinstance(alternatives, list) or not alternatives:
            raise ValueError("weighted rule needs nonempty alternatives")
        for alt in alternatives:
            require_fields(alt, {"offset", "decrease", "proof"} | ({"rows"} if kind == "cover" else set()),
                           "weighted alternative")
        transitions = self.transitions(kind, node, formula)
        if len(transitions) != len(alternatives):
            raise ValueError(f"wrong number of alternatives for {kind}")
        vector = []
        for alt, (residual, offset) in zip(alternatives, transitions):
            decrease = len(formula.clauses) - len(residual.clauses)
            if type(alt["decrease"]) is not int or alt["decrease"] != decrease:
                raise ValueError("incorrect weighted clause decrease")
            if parse_weight(alt["offset"]) != offset:
                raise ValueError("incorrect weighted offset")
            vector.extend(decrease + d for d in self.strategy(alt["proof"], residual))
        return tuple(vector)

    @staticmethod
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


def check_certificate(certificate):
    require_fields(certificate, {"format", "profile", "target", "cases"}, "weighted certificate")
    profile = certificate["profile"]
    if certificate["format"] != FORMAT or profile not in PROFILES:
        raise ValueError("unknown weighted format or dispatcher profile")
    checker = WeightedChecker(parse_target(certificate["target"]), profile)
    # Fixed part of this profile: normalize/pure/resolve11 to a fixpoint;
    # strict branching cases first, then (2,2), then (2,1) with a nonunit
    # minority. The remaining (2,1) units are the nonrecursive matching case.
    checker.check_bound(("strict", "balanced/high-nonunit"), (3, 2))
    checker.check_bound(("strict", "high-unit"), (4, 1))
    raw_cases = certificate["cases"]
    if not isinstance(raw_cases, list):
        raise ValueError("weighted cases must be a list")
    remaining = dict(cases())
    for item in raw_cases:
        if not isinstance(item, dict):
            raise ValueError("weighted case must be an object")
        family = item.get("family")
        refined = family == "balanced22" and profile == REFINED_PROFILE
        if family == "balanced22":
            require_fields(item, {"family", "coverage" if refined else "proof"}, "balanced22 case")
            key = (family,)
        elif family == "minority21":
            require_fields(item, {"family", "neighbor_positive", "placements", "proof"}, "minority21 case")
            placements, positive = item["placements"], item["neighbor_positive"]
            if (type(positive) is not int or not isinstance(placements, list) or
                    len(placements) != 2 or not all(type(p) is int for p in placements)):
                raise ValueError("invalid weighted placement")
            key = (family, positive, tuple(placements))
        else:
            raise ValueError(f"unknown weighted case {family!r}")
        if key not in remaining:
            raise ValueError(f"unexpected or duplicate weighted case {key}")
        try:
            expected = remaining.pop(key)
            if refined:
                checker.coverage(item["coverage"], expected, key)
            else:
                checker.check_bound(key, checker.strategy(item["proof"], expected))
        except ValueError as error:
            raise ValueError(f"{key}: {error}") from error
    if remaining:
        raise ValueError(f"missing weighted cases: {sorted(remaining)}")
    return checker


class VerificationError(Exception):
    pass


def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON field {key!r}")
        result[key] = value
    return result


def load_and_check(filename):
    import json

    try:
        with open(filename, "r", encoding="utf-8") as stream:
            return check_certificate(json.load(stream, object_pairs_hook=unique_json_object))
    except ValueError as error:
        raise VerificationError(str(error)) from error
