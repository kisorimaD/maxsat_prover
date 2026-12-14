"""Strict graph reader and independent replay of weighted dispatcher profiles."""

from collections import Counter
from fractions import Fraction
import json

from ..check import WeightedChecker, cases, unique_json_object
from ..formula import is_id, parse_formula, parse_weight, require_fields
from ..refine import choice_key, expected_children
from .fold import PROFILE as FOLD_PROFILE, OBJECTIVE, fold, guard_delete

PROFILE = "weighted-compat-v1"
PRIORITY_PROFILE = "weighted-priority-v2"
MINONES_PROFILE = "minones-v2"
COMPONENTS_PROFILE = "minones-components-sat-v2"
SIGNED_PROFILE = "signed-conditions-v2"
PROFILES = (PROFILE, FOLD_PROFILE, PRIORITY_PROFILE, MINONES_PROFILE, COMPONENTS_PROFILE, SIGNED_PROFILE)
STRICT = ((3, 2), (4, 1))


def rational(pair):
    if (type(pair) is not list or len(pair) != 2 or type(pair[0]) is not int
            or not is_id(pair[1])):
        raise ValueError("expected integer pair with positive denominator")
    return Fraction(*pair)


def pair(value):
    return [value.numerator, value.denominator]


def rank(formula):
    # For equal m the compatibility rules retain the same opaque tails
    # or delete some of them. Count only the explicit occurrences.
    return len(formula.clauses), sum(len(c.literals) for c in formula.clauses)


class Replay:
    def __init__(self, header, profile):
        require_fields(header, {"kind", "format", "profile", "bases", "features", "origin",
                                "depth", "inspections"} | ({"objective"} if profile == FOLD_PROFILE else set()),
                       "header")
        if profile == FOLD_PROFILE and header["objective"] != OBJECTIVE:
            raise ValueError("wrong reward convention")
        if (header["kind"] != "header" or header["format"] != "local-proof-v2"
                or header["profile"] != profile or profile not in PROFILES
                or header["features"] != ["m"] or header["origin"] != "derived"):
            raise ValueError("unsupported header")
        require_fields(header["bases"], {"q"}, "bases")
        self.q = rational(header["bases"]["q"])
        if self.q <= 1:
            raise ValueError("q must exceed one")
        for field in ("depth", "inspections"):
            if type(header[field]) is not int or not 0 <= header[field] <= 3:
                raise ValueError("invalid search limits")
        self.header = header
        self.nodes = {}
        self.used = set()
        self.active = set()
        self.memo = {}
        self.costs = {}
        self.inspections = 0

    def get(self, ref):
        if not is_id(ref) or ref not in self.nodes:
            raise ValueError(f"invalid node reference {ref!r}")
        if ref in self.active:
            raise ValueError(f"cycle at {ref}")
        self.used.add(ref)
        return self.nodes[ref]

    def strategy(self, ref, formula, key, initial, budget):
        node = self.get(ref)
        context = (formula, key, initial, budget)
        if ref in self.memo:
            previous, cost = self.memo[ref]
            if previous != context:
                raise ValueError("shared strategy with different context")
            return cost
        self.active.add(ref)
        kind = node["kind"]
        fields = {"id", "kind", "formula", "cost"}
        if kind in ("branch", "minority", "cover"):
            budget -= 1
            if budget < 0:
                raise ValueError("branch depth exceeded")
        if kind == "fold" and self.header["profile"] == FOLD_PROFILE:
            fields.update(("internal", "groups", "alternatives"))
        elif kind == "guard_delete" and self.header["profile"] == FOLD_PROFILE:
            fields.update(("guard", "alternatives"))
        elif kind == "cover":
            fields.update(("variables", "alternatives"))
        elif kind in ("branch", "minority", "resolve11", "pure"):
            fields.update(("pivot", "alternatives"))
        elif kind == "normalize":
            fields.add("alternatives")
        elif kind != "call":
            raise ValueError("unsupported strategy rule")
        require_fields(node, fields, kind)
        if parse_formula(node["formula"]) != formula:
            raise ValueError(f"wrong formula at {ref}")
        if kind == "call":
            if rank(formula) >= initial or len(formula.clauses) >= initial[0]:
                raise ValueError("call without progress in m")
            cost = Fraction(1)
        else:
            alts = node["alternatives"]
            if not isinstance(alts, list) or not alts:
                raise ValueError("empty alternatives")
            for alt in alts:
                require_fields(alt, {"child", "powers", "offset"} |
                               ({"rows"} if kind == "cover" else set()), "alternative")
            if kind == "fold":
                steps = [fold(formula, node["internal"], node["groups"])]
            elif kind == "guard_delete":
                steps = [guard_delete(formula, node["guard"])]
            else:
                steps = WeightedChecker.transitions(kind, node, formula)
            if len(steps) != len(alts):
                raise ValueError("incomplete alternatives")
            cost = Fraction(0)
            for alt, (child, offset) in zip(alts, steps):
                if parse_weight(alt["offset"]) != offset:
                    raise ValueError(f"wrong offset at {ref}")
                if (kind in ("normalize", "pure", "resolve11", "fold", "guard_delete")
                        and rank(child) >= rank(formula)):
                    raise ValueError("nondecreasing rewrite")
                delta = len(child.clauses) - len(formula.clauses)
                if alt["powers"] != [delta] or type(alt["powers"][0]) is not int:
                    raise ValueError(f"wrong exponent at {ref}")
                cost += self.q ** delta * self.strategy(alt["child"], child, key, initial, budget)
        if rational(node["cost"]) != cost:
            raise ValueError(f"wrong mass at {ref}")
        self.active.remove(ref)
        self.memo[ref] = context, cost
        return cost

    def obligation(self, ref, formula, key, depth=0):
        node = self.get(ref)
        if node["kind"] != "inspect":
            cost = self.strategy(ref, formula, key, rank(formula), self.header["depth"] + 1)
            if cost > 1:
                raise ValueError(f"bound exceeded for {key}")
            self.costs[key] = cost
            return
        require_fields(node, {"kind", "id", "clause", "children"}, "inspection")
        if (key[0] != "balanced22" or depth >= self.header["inspections"]
                or not isinstance(node["children"], list)):
            raise ValueError("inspection outside profile")
        self.active.add(ref)
        self.inspections += 1
        remaining = dict(expected_children(formula, node["clause"]))
        for edge in node["children"]:
            require_fields(edge, {"choice", "child"}, "inspection child")
            choice = choice_key(edge["choice"])
            if choice not in remaining:
                raise ValueError("duplicate or unknown scenario")
            self.obligation(edge["child"], remaining.pop(choice), key + (choice,), depth + 1)
        if remaining:
            raise ValueError("missing scenario")
        self.active.remove(ref)

    def verify(self, ref):
        root = self.get(ref)
        require_fields(root, {"id", "kind", "strict", "cases", "terminal"}, "dispatcher")
        if (root["kind"] != "dispatcher" or not isinstance(root["cases"], list)
                or not isinstance(root["strict"], list) or len(root["strict"]) != len(STRICT)):
            raise ValueError("invalid dispatcher")
        for drops, hint, name in zip(STRICT, root["strict"], ("balanced/high-nonunit", "high-unit")):
            cost = sum(self.q ** -d for d in drops)
            if cost > 1 or rational(hint) != cost:
                raise ValueError("invalid strict bound")
            self.costs["strict", name] = cost
        remaining = dict(cases())
        for entry in root["cases"]:
            if not isinstance(entry, dict):
                raise ValueError("invalid case")
            if entry.get("family") == "balanced22":
                require_fields(entry, {"family", "child"}, "balanced22")
                key = ("balanced22",)
            else:
                require_fields(entry, {"family", "child", "neighbor_positive", "placements"}, "minority21")
                roles = entry["placements"]
                if (entry["family"] != "minority21" or not is_id(entry["neighbor_positive"])
                        or not isinstance(roles, list) or not all(type(r) is int for r in roles)):
                    raise ValueError("invalid minority case")
                key = ("minority21", entry["neighbor_positive"], tuple(roles))
            if key not in remaining:
                raise ValueError("unknown or repeated case")
            self.obligation(entry["child"], remaining.pop(key), key)
        if remaining:
            raise ValueError("missing root cases")
        # Only the residual dispatcher class after every preceding case
        # has been discharged can appeal to this profile's terminal.
        terminal = self.get(root["terminal"])
        require_fields(terminal, {"id", "kind", "lemma"}, "terminal")
        if terminal["kind"] != "terminal" or terminal["lemma"] != "matching-v1":
            raise ValueError("unknown terminal")
        if len(self.used) != len(self.nodes):
            raise ValueError("unreachable node")
        worst = max(self.costs.values())
        return dict(profile=self.header["profile"], origin="derived", status="conditional", q=pair(self.q),
                    rewrites=dict(Counter(n["kind"] for n in self.nodes.values()
                                          if n["kind"] in ("fold", "guard_delete"))),
                    nodes=len(self.nodes), inspections=self.inspections, open=0,
                    parameters={k: self.header[k] for k in ("depth", "inspections")},
                    families=dict(Counter(k[0] for k in self.costs)), maximum=pair(worst),
                    tightest=[k for k, v in self.costs.items() if v == worst],
                    lemmas=[dict(id="matching-v1", nodes=[terminal["id"]],
                                 scope="Normalized residual with only (2,1) variables up to sign, "
                                       "each minority occurrence a unit clause",
                                 statement="Positive weighted MaxSAT on this class is solvable in "
                                           "polynomial time by weighted edge cover with penalties "
                                           "and maximum weight matching.")])


def verify(lines, profile=PROFILE):
    records = (json.loads(line, object_pairs_hook=unique_json_object) for line in lines)
    if profile in (COMPONENTS_PROFILE, SIGNED_PROFILE):
        from .experiments import replay_experiment
        return replay_experiment(profile,records)
    if profile == MINONES_PROFILE:
        from .minones import verify_minones
        return verify_minones(next(records, None), records)
    if profile == PRIORITY_PROFILE:
        from .weighted_dispatch import verify_priority
        return verify_priority(next(records, None), records)
    replay = Replay(next(records, None), profile)
    for node in records:
        if not isinstance(node, dict) or not isinstance(node.get("kind"), str):
            raise ValueError("invalid node")
        if node["kind"] == "root":
            require_fields(node, {"kind", "child"}, "root")
            if any(True for _ in records):
                raise ValueError("data after root")
            return replay.verify(node["child"]), replay.costs
        ref = node.get("id")
        if not is_id(ref) or ref in replay.nodes:
            raise ValueError("invalid or duplicate node id")
        replay.nodes[ref] = node
    raise ValueError("missing root")
