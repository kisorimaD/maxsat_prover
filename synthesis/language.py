"""Public syntax shared by the search, executor and independent v3 reader.

This module defines the vocabulary, not the meaning of any transition.
A profile chooses a subset of a closed registry. No user-supplied code,
lemmas or executable expressions are accepted.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WEIGHTED = "weighted-synthesis-v3"
MINONES = "minones-synthesis-v3"
FORMAT = "synthesis-proof-v3"
MATCHING = "matching-v1"
TINY = 6
FIELDS = ("degree", "positive", "negative", "majority", "minority",
          "rare-length", "binary-contacts")
SCOPES = ("formula", "exists-variable", "selected")
OPS = ("<", "<=", "=", ">=", ">")
ACTIONS = ("assign-both", "minority", "group-cover", "fold")
OBSERVE = ("empty-tail", "expose-neighbour")
SELECT = ("first", "max-degree")
TERMINALS = ("matching", "tiny")
REGISTRY = {
    MATCHING: {
        "scope": "Normalized all-soft formula with every variable of type (2,1) up to sign and a unit rare clause.",
        "statement": "Minimum weight edge cover with vertex penalties is solved in polynomial time by maximum weight matching of positive savings over cheapest single-endpoint costs.",
    },
}
PRIORITY_HASH = "bc9a9833de727ad8a32efdd92f5988cd5896807e8ed7cf8c6f4cb1f1ab7fe842"
CONTACT = "contact-incidence-v1"
SHORT_MEASURE = "weighted-priority-short"
TRIPLES = "weighted-triples"


def registry(kind):
    if kind != "priority":
        return REGISTRY if kind != "coupled" else {}
    data = (ROOT/"profiles/priority_lemmas.json").read_bytes()
    require(hashlib.sha256(data).hexdigest() == PRIORITY_HASH, "unknown priority registry")
    rules = {f"priority.{k}-v1": dict(scope=v[0], statement=v[1]) for k, v in read_json(data).items()}
    rules[CONTACT] = dict(
        scope="Clean connected mixed residual after pair, nonunit rare and balanced contact exclusions.",
        statement="At exact drops (5,1) after immediately processing the adjacent triple, "
                  "only the centre and the triple disappear on the left. On the right no two "
                  "shortened binary clauses can yield units of the same variable. Every surviving "
                  "variable has degree at least three. Every four adjacent to a triple is a singleton.")
    return rules
LANGUAGE = dict(version="3.0", weights="positive binary integers", objective="maximize-reward",
                fields=FIELDS, scopes=SCOPES, operators=OPS, actions=ACTIONS,
                inspect=OBSERVE, select=SELECT, terminals=TERMINALS, tiny_m=TINY,
                binding="path-indexed existential sets, least variable ID breaks ties",
                exposure="closed variables, orient the observed literal positive, all signed placements",
                normal_form="keep instances, remove tautologies/empty clauses, pure and weighted 11",
                substitution="signed product with dominance on guaranteed clause IDs",
                mass="sum at recursive frontier, max at observable choices",
                finite=dict(order="ternary clause index, then weight", site="zero-based incident row",
                            assignment="depth-bounded binary partitions of visible bits",
                            group="all proper signed products with progress on the entire information set",
                            fold="canonical shortest two-column single-use rewrite on the first two names"),
                manual="fixed decision prefix with holes or sha256 of a complete imported tree",
                additional_branch_depth=True, max_group=4,
                priority=dict(features="qABCUV", objective="minimize-penalty",
                              actions=["unit-dominance", "table"], observe=["boundary"],
                              table="minimize penalty over pivot at fixed boundary, compress equal sibling costs",
                              guard="checked substitution or reduction, cleanup, strict rank and joint mass <= 1",
                              registry=PRIORITY_HASH),
                coupled=dict(observations=["consequence-alias", "pair-available"], mu="7611/10000",
                             operations=["pin", "mark"], budget="ones", mark_limit=1))

# The semantic contract is part of the proof header digest, independently
# of which subset the researcher enables. Readers reject another contract.
LANGUAGE["semantics"] = {
    "formula": "m counts all remaining clause instances, including repeated bodies",
    "degree": "positive + negative on the unsigned variable ID before orienting",
    "positive": "number of clauses containing the positive literal",
    "negative": "number of clauses containing the negative literal",
    "majority": "max(positive, negative), positive orientation on ties",
    "minority-count": "min(positive, negative)",
    "rare-length": "full width of the unique minority clause if minority-count = 1, otherwise zero",
    "binary-contacts": "number of incident width-two clauses",
    "exists-variable": "yes binds the entire eligible set, no excludes those types globally",
    "selected": "only the current binding is tested, maximum is relative to its witness set",
    "first": "least eligible variable ID",
    "max-degree": "greatest eligible degree then least ID",
    "empty-tail": "test the disjunction of all literals outside the closed names for emptiness",
    "expose-neighbour": "empty or first unseen literal, all signed occurrences and new external slots",
    "symbolic": "saturated counts are lower bounds, exposure needs an exhaustive finite neighbour domain",
    "assign-both": "two assignments with opposite values of the pivot",
    "minority": "force visible literals of the unique opposite clause false on the minority side",
    "group-cover": "signed-product images preserve a superset of every row's guaranteed clause IDs",
    "fold": "adjacent two-column single-use rewrite, equal minimal unsatisfied supports, fresh selectors",
    "resolve11": "join tails at minimum weight, credit maximum reward, recover by local maximization",
    "normalization": "credit tautologies, discard empty clauses, saturate pure and resolve11, restart",
    "tiny": "maximize reward by union of satisfied clause masks at m <= 6",
    "matching": "all variables oriented (2,1) with unit rare clause, matching-v1",
    "measure-m": "q^m with strict clause decrease to every call, reward offsets outside mass",
    "priority-high": "maximum degree >= 5, vector (m,0,2*n3+n4,0,0,u)",
    "priority-low": "maximum degree <= 4, vector (m,n3,n4,[n3>0],u,0)",
    "priority-u": "units of degree three or degree four with same-sign multiplicity at least two",
    "priority-transition": "subtract parent vector after cleanup, multiply qABCUV powers per call, add",
    "unit-dominance": "unit weight at least total opposite weight licenses the fixed truth",
    "coupled": "q^remaining_ones times mu^disjoint_marks, fresh strong pairs only",
}


def language(config):
    """Keep the original six-coordinate contract stable across extensions."""
    if config["measure"] == TRIPLES:
        return dict(LANGUAGE, version="3.4", triples={
            "mass": "q^m * discount^n3 after normalization, q*discount > 1",
            "guard": "delete one guard literal of degree >=4 covering every occurrence of another variable",
            "injection": "match triples, remove closed blocks, repeat after reserving two majority slots",
            "external": "at most d old unnamed triples lost via erased ancestors and surviving binary joins",
            "exact": "at unchanged raw drop retain visible triples and lose at most max(0,c-2) triples from c erased tails",
            "joint": "one visible pivot and a minority unit, joint drops by degree cap and guard exclusion",
        })
    if config["domain"].get("components"):
        return dict(LANGUAGE, version="3.2", components={
            "where": "after normalization, before dispatch, on every recursive call",
            "partition": "connected components of clause instances linked by common variables",
            "objective": "sum rewards, union disjoint assignments, include each recursive call",
            "bound": "each normalized component has at least three clauses, 2/q^3 <= 1",
        })
    if config["measure"] != SHORT_MEASURE:
        return LANGUAGE
    priority = dict(LANGUAGE["priority"], features="qABCUVD",
        short="D counts all clauses of width one or two, in both modes",
        width_ray="at least four literals, charge each extra live neighbour by B or A/B",
        cleanup="number of clauses with at least three literals is nonincreasing",
        private="use q*D^4 in the auxiliary induction inequalities")
    if config["domain"].get("incidence"):
        priority.update(
            private="at most one new wide slot before cleanup, use q*D^2 in auxiliary inequalities",
            mixed_six="enumerate three shared positive widths, lost triple and four capacities, live incidences",
            cubic="pair exclusion, prior units and joint neighbour counts on exact drops (4,3)")
        if config["domain"].get("marked"):
            priority.update(
                features="qABCUVDE",
                mark="at maximum degree five, min(2, number of fives with a repeated-sign unit), zero otherwise",
                five="compare every order of unit, collision and ordinary by E dominance, singleton last, "
                     "ties by absolute variable. Collision means a unit-free 3+2 with one sign paired "
                     "in two binary positions with opposite literals of another variable",
                private="at most 2d+1 original slots on nontrivial cleanup, charge q D^2 E^2",
                exact_five="joint widths 2,3,>=4, count new units outside opposite long positions",
                large="at six-one split on additional disappearances and number of long clauses",
                balanced="unit on pivot, unavailable slots, survivor and binary contacts, widths on exact splits",
                rare="counted units or live losses, forced triple with no external neighbour at five-two",
                mixed_tail="joint binary contacts, sharing capacities and erased units at seven and eight",
                cubic_tail="exact minority drop two, count live joins and full triples to force ternary positions")
            return dict(LANGUAGE, version="3.5", priority=priority)
        return dict(LANGUAGE, version="3.3", priority=priority)
    return dict(LANGUAGE, version="3.1", priority=priority)


def encode(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def digest(value):
    return hashlib.sha256(encode(value).encode()).hexdigest()


def read_json(line):
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate JSON field")
        return result

    def reject(s):
        raise ValueError(f"non-integral JSON number {s} (use a rational string)")

    return json.loads(line, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def fields(obj, required, optional=()):
    require(type(obj) is dict and set(required) <= obj.keys() <= set(required) | set(optional),
            f"expected {sorted(required)} and at most {sorted(optional)}")


def integer(x, low, high):
    require(type(x) is int and low <= x <= high, f"expected an integer in [{low}, {high}]")
    return x


def choices(values, allowed):
    require(type(values) is list and all(type(v) is str and v in allowed for v in values)
            and len(set(values)) == len(values), f"expected distinct choices from {allowed}")
    return sorted(values)


def thresholds(values, low, high):
    require(type(values) is list and values, "expected a nonempty value list")
    return sorted({integer(value, low, high) for value in values})


def rational(x):
    require(type(x) in (str, int), "use a rational string")
    try:
        value = Fraction(x)
    except (ValueError, ZeroDivisionError) as e:
        raise ValueError("bad rational") from e
    require(value > 1, "target must exceed one")
    return str(value)


def tests(config):
    return sorted({(p["scope"], p["field"], p["op"], v)
                   for p in config["predicates"] for v in p["values"]})


def domain(data):
    require(type(data) is dict, "expected domain")
    kind = data.get("kind")
    if kind == "template":
        fields(data, ["kind", "positive", "negative", "neighbours"], ["order", "rare"])
        p, n = (integer(data[k], 1, 29) for k in ("positive", "negative"))
        require(3 <= p+n <= 30, "normalized template degree")
        order = data.get("order", [1]*p + [-1]*n)
        require(type(order) is list and all(type(s) is int for s in order)
                and sorted(order) == [-1]*n+[1]*p, "invalid signed clause order")
        rare = data.get("rare", "any")
        require(rare == "any" or (n == 1 and rare in ("unit", "nonempty")), "rare tail")
        degrees = set()
        require(type(data["neighbours"]) is list and data["neighbours"], "empty neighbourhood")
        for d in data["neighbours"]:
            require(type(d) is list and len(d) == 2, "expected signed degrees")
            a, b = (integer(x, 1, 29) for x in d)
            require(3 <= a+b <= 30, "invalid neighbour degree")
            degrees.update(((a, b), (b, a)))
        return dict(data, order=order, rare=rare, neighbours=[list(x) for x in sorted(degrees)])
    if kind == "finite":
        fields(data, ["kind", "variables"], ["clauses", "weights", "repeats", "width", "signature"])
        repeats = data.get("repeats", False)
        require(type(repeats) is bool, "repeats must be a boolean")
        bench = dict(kind=kind, variables=thresholds(data["variables"], 2, 4),
                    clauses=thresholds(data.get("clauses", list(range(1, 7))), 1, 6),
                    weights=thresholds(data.get("weights", [1]), 1, 2**63-1),
                    repeats=repeats, width=integer(data.get("width", 3), 1, 3))
        if "signature" in data:
            sig = data["signature"]
            require(type(sig) is list and bench["variables"] == [len(sig)], "wrong signature arity")
            for pair in sig:
                require(type(pair) is list and len(pair) == 2, "expected majority and minority")
                a, b = [integer(v, 1, 5) for v in pair]
                require(a >= b and 3 <= a+b <= max(bench["clauses"]), "inadmissible signature")
            bench["signature"] = sorted(sig)
        return bench
    if kind == "priority":
        fields(data, ["kind", "policy"], ["incidence", "marked"])
        require(data["policy"] in ("compatibility", "free"), "unknown priority mode")
        require("incidence" not in data or data["incidence"] is True, "expected incidence=true")
        require("marked" not in data or (data["marked"] is True and data.get("incidence") is True),
                "marked=true requires incidence=true")
        return dict(data)
    if kind == "symbolic" and "components" in data:
        fields(data, ["kind", "components"])
        require(type(data["components"]) is bool, "components must be a boolean")
        return dict(data) if data["components"] else dict(kind=kind)
    if kind == "symbolic" and "discount" in data:
        fields(data, ["kind", "discount"])
        require(type(data["discount"]) is str, "expected a rational discount")
        try:
            a = Fraction(data["discount"])
        except (ValueError, ZeroDivisionError) as e:
            raise ValueError("invalid discount") from e
        require(0 < a < 1, "discount must be strictly between zero and one")
        return dict(data, discount=str(a))
    require(kind in ("symbolic", "coupled"), "unknown domain")
    fields(data, ["kind"])
    return dict(data)


def normalize(data):
    fields(data, ["profile", "target", "measure", "predicates", "select", "actions", "inspect", "limits"],
           ["domain", "seed", "mode", "lemmas", "terminals", "fixed", "imported"])
    d = domain(data.get("domain", {"kind": "symbolic"}))
    kind = d["kind"]
    require(data["profile"] == (MINONES if kind == "coupled" else WEIGHTED), "profile mismatch")
    short = data["measure"] == SHORT_MEASURE
    require(not d.get("incidence") or short, "incidence refinement requires the short measure")
    require(("discount" in d) == (data["measure"] == TRIPLES), "discount requires the degree-three measure")
    require("discount" in d or (short and kind == "priority" and d["policy"] == "free") or
            data["measure"] == {"priority": "weighted-priority", "coupled": "minones"}.get(kind, "m"),
            "wrong measure for domain")
    cfg = dict(data, domain=d, target=rational(data["target"]),
               seed=integer(data.get("seed", 0), 0, 2**63-1), mode=data.get("mode", "reach"))
    if d.get("components"):
        require(Fraction(cfg["target"])**3 >= 2, "component certificate requires q^3 >= 2")
    if "discount" in d:
        require(Fraction(cfg["target"])*Fraction(d["discount"]) > 1, "q times discount must exceed one")
    require(cfg["mode"] in ("reach", "optimize"), "unknown search mode")
    cfg["lemmas"] = choices(data.get("lemmas", []), registry(kind))
    cfg["terminals"] = choices(data.get("terminals", []), TERMINALS if kind == "symbolic" else ())
    require("matching" not in cfg["terminals"] or MATCHING in cfg["lemmas"],
            "matching requires an allowed lemma")
    cfg["select"] = choices(data["select"], SELECT)
    actions, inspect = ACTIONS, OBSERVE
    if kind == "coupled":
        actions, inspect = ("pin", "mark"), LANGUAGE["coupled"]["observations"]
    if kind == "priority":
        actions = (*actions, *LANGUAGE["priority"]["actions"])
        inspect = ("expose-neighbour", *LANGUAGE["priority"]["observe"])
    cfg["inspect"] = choices(data["inspect"], inspect)
    cfg["actions"] = choices(data["actions"], actions)
    predicates = {}
    require(type(data["predicates"]) is list, "expected predicates")
    for p in data["predicates"]:
        fields(p, ["scope", "field", "op", "values"])
        require(p["scope"] in SCOPES and p["op"] in OPS, "invalid predicate")
        allowed = ("m",) if p["scope"] == "formula" else FIELDS
        require(p["field"] in allowed, "no semantics for predicate")
        name = (p["scope"], p["field"], p["op"])
        predicates.setdefault(name, set()).update(thresholds(p["values"], 0, 10**9 if kind == "priority" else 30))
    # Splitting one family across several entries must not turn a searched
    # threshold into a collection of supposedly fixed thresholds.
    cfg["predicates"] = sorted((dict(scope=s, field=f, op=op, values=sorted(values))
                                for (s, f, op), values in predicates.items()), key=encode)
    limits = dict(tests=0, inspections=0, branch_depth=0, variables=4, states=100000)
    if kind == "priority":
        limits.update(ring=3, rounds=2, centres=16, boundary=4)
    if kind == "coupled":
        limits.update(pins=3)
    fields(data["limits"], [], limits)
    limits.update(data["limits"])
    for k, v in limits.items():
        integer(v, 1 if k in ("variables", "rounds") else 0,
                dict(tests=12, inspections=6, branch_depth=3, variables=4, states=10**9,
                     pins=3, ring=8, rounds=8, centres=128, boundary=6)[k])
    if kind == "priority":
        require(limits["ring"] >= 2 and limits["branch_depth"] <= 1, "expected a ring and at most two steps")
        require(all(p["scope"] != "selected" for p in cfg["predicates"]), "priority classifier precedes selection")
    cfg["limits"] = limits
    if kind == "coupled":
        require(not predicates and not cfg["select"] and not cfg["lemmas"], "unexpected coupled catalogue")
    if kind == "finite":
        require(len(d["weights"]) <= 64, "at most 64 distinct finite weights")
    if "fixed" in data:
        require(kind in ("symbolic", "finite") and type(data["fixed"]) is dict,
                "fixed fragments require a decision tree")
    if "imported" in data:
        key = data["imported"]
        require("fixed" not in data and type(key) is str and len(key) == 64 and
                all(c in "0123456789abcdef" for c in key), "expected the digest of a complete tree")
    return cfg
