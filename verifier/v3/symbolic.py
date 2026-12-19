"""Independent path replay for unbounded Weighted MaxSAT.

Saturated multiplicities stand for every larger value. Tests are constant
on each resulting cell. Increasing an unsaturated branch drop by one
multiplies that contribution by 1/q < 1. No local enumeration may rely on
a saturated multiplicity being exact.
"""
from copy import copy
from fractions import Fraction

from synthesis.language import MATCHING, TINY, TRIPLES, encode, fields, require, tests
from . import local
from .decision import compare, frozen, validate_selection, validate_test


def value(cell, predicate):
    p, n, width, count = cell
    _, field, op, threshold = predicate
    x = dict(degree=p+n, positive=p, negative=n, majority=max(p, n), minority=min(p, n),
             **{"rare-length": width, "binary-contacts": count})[field]
    return compare(x, op, threshold)


class Facts:
    def __init__(self, cfg):
        bounds = {}
        for _, name, _, threshold in tests(cfg):
            bounds[name] = max(bounds.get(name, 0), threshold+1)
        self.ray = max([5]+[v for k, v in bounds.items() if k not in ("rare-length", "binary-contacts")])
        self.m_ray = max(TINY+1, bounds.get("m", 0))
        self.ms = set(range(3, self.m_ray+1))
        contact = bounds.get("binary-contacts", 0)
        length = max(3 if contact else 2, bounds.get("rare-length", 0))
        self.global_cells = set()
        for degree in range(3, self.ray*2+1):
            for positive in range(max(1, degree-self.ray), min(degree, self.ray+1)):
                negative = degree-positive
                unique = 1 in (positive, negative)
                for rare in (range(1, length+1) if unique else [0]):
                    for binary in range(contact+1):
                        if contact and rare == 2 and binary == 0:
                            continue
                        if self.ray not in (positive, negative) and binary > degree-int(unique and rare != 2):
                            continue
                        self.global_cells.add((positive, negative, rare, binary))
        self.witnesses = {}
        self.source = self.by = None
        self.selection = set()

    def domain(self, name):
        if name == "all":
            return self.global_cells
        return {c for c in self.global_cells if value(c, self.witnesses[name])}

    def choose(self, node):
        result = copy(self)
        result.source, result.by = node["source"], node["by"]
        result.selection = self.domain(result.source)
        return result

    def restrict(self, node, yes):
        result = copy(self)
        atom = node["test"]
        if atom[0] == "formula":
            result.ms = {m for m in self.ms if compare(m, atom[2], atom[3]) == yes}
            if not result.ms:
                return None
            if self.m_ray not in result.ms:
                result.global_cells = {c for c in self.global_cells if sum(c[:2]) <= max(result.ms)}
        elif atom[0] == "selected":
            result.selection = {c for c in self.selection if value(c, atom) == yes}
        elif yes:
            result.witnesses = {**self.witnesses, node["witness"]: atom}
        else:
            result.global_cells = {c for c in self.global_cells if not value(c, atom)}
        result.selection = result.selection & result.global_cells
        if result.source:
            if not result.selection:
                return None
            if self.by == "max-degree" and not any(self.ray in c[:2] for c in result.selection):
                # If selected from an existential set, maximality outside
                # that set has not been justified.
                upper = max(sum(c[:2]) for c in result.selection)
                result.global_cells = result.global_cells - {
                    c for c in result.domain(result.source) if sum(c[:2]) > upper}
        if not result.global_cells or not all(result.domain(w) for w in result.witnesses):
            return None
        return result


def normalized_neighbourhood(node, facts):
    cells = facts.global_cells
    if any(facts.ray in c[:2] or sum(c[:2]) > 30 for c in cells):
        # Empty tables allow only shape tests. local.outcomes rejects any
        # attempted exposure in the absence of a finite exhaustive domain.
        degrees = []
    else:
        degrees = sorted({(x, y) for p, n, _, _ in cells for x, y in ((p, n), (n, p))})
    require(encode(node["neighbours"]) == encode(degrees), "undischarged neighbour classes")
    shapes = {tuple(sorted(c[:2], reverse=True)) for c in facts.selection}
    require(len(shapes) == 1, "unknown centre multiplicities")
    p, n = shapes.pop()
    require(p+n <= 30 and facts.ray not in (p, n) and encode(node["degree"]) == encode([p, n]),
            "wrong or unbounded centre class")
    lengths = {c[2] for c in facts.selection}
    shape = "unit" if lengths == {1} else "any" if lengths & {0, 1} else "nonempty"
    require(node["rare"] == shape, "rare width not implied")
    return local.initial([1]*p+[-1]*n, shape), degrees


def replay(tree, report):
    cfg = report.config
    root = Facts(cfg)
    report.extra.update(normalization=["deduplicate literals", "account for tautologies and empty clauses",
                                       "pure", "weighted resolve11", "restart at root after every call"],
                        degree_ray=root.ray, ray_ratio=str(1/report.q),
                        empty_terminal="zero residual reward", dispatch=[])
    discount = Fraction(1)
    if cfg["measure"] == TRIPLES:
        from .triples import induction
        discount = induction(report)
    base = report.q*discount

    def visit(node, facts, index, path, manual):
        report.nodes += 1
        fixed = frozen(node, manual, path, report)
        kind = node["kind"]
        if facts is None:
            fields(node, ["kind"])
            require(kind == "impossible", "expected a proved contradiction")
            return Fraction(0)
        if kind == "test":
            atom = validate_test(node, facts.source, index, cfg)
            children = [visit(node[key], facts.restrict(node, key == "yes"), index+1,
                              path+[[atom, key]], fixed.get(key)) for key in ("yes", "no")]
            return None if None in children else max(children)
        if kind == "select":
            validate_selection(node, facts.witnesses, cfg)
            return visit(node["next"], facts.choose(node), index,
                         path+[["select", node["source"], node["by"]]], fixed.get("next"))
        if kind == "open":
            return report.open_node(node, path)
        first, start_nodes = len(report.leaves), report.nodes
        if kind == "terminal":
            name = node["name"]
            require(name in cfg["terminals"], "terminal unavailable")
            if name == "matching":
                fields(node, ["kind", "name", "lemma"])
                require(node["lemma"] == MATCHING and all(p+n == 3 and length == 1
                        for p, n, length, _ in facts.global_cells), "matching precondition or lemma")
                cost = report.leaf(path, name, Fraction(0), [MATCHING])
            else:
                fields(node, ["kind", "name", "bound"])
                require(node["bound"] == TINY and max(facts.ms) <= TINY, "unproved tiny terminal")
                cost = report.leaf(path, name, Fraction(0), work=f"at most {2**TINY} masks per variable")
        else:
            require(facts.source and node["binding"] == facts.source, "wrong centre binding")
            if kind == "assign-both":
                fields(node, ["kind", "binding", "drops"])
                require(kind in cfg["actions"], "assignment unavailable")
                scenarios, bad = set(), set()
                for p, n, r, _ in facts.selection:
                    # Falsification of an opposite unit also deletes one instance.
                    a, b = max(p, n)+int(r == 1), min(p, n)
                    price = (base**-a + base**-b) / (discount if p+n == 3 else 1)
                    scenarios.add((price, (a, b)))
                    if price > 1:
                        bad.add((p, n, r))
                upper, worst = max(scenarios)
                require(encode(node["drops"]) == encode(worst), "wrong monotone assignment bound")
                cost = report.leaf(path, kind, upper, drops=list(worst),
                                   expensive_positive_negative_rare=sorted(bad), degree_ray=facts.ray)
            else:
                fields(node, ["kind", "binding", "degree", "rare", "neighbours", "proof"])
                require(kind == "local", "unknown symbolic action")
                formula, degrees = normalized_neighbourhood(node, facts)
                cost = local.replay(node["proof"], formula, degrees, cfg["limits"]["inspections"], report, path)
        if fixed:
            report.manual_extra += report.nodes - start_nodes
        report.extra["dispatch"].append(dict(
            path=path, binding=facts.source, selection=facts.by,
            global_degrees=sorted({c[:2] for c in facts.global_cells}),
            selected_degrees=sorted({c[:2] for c in facts.selection}),
            witnesses=dict(facts.witnesses), m_bins=sorted(facts.ms), m_ray=facts.m_ray,
            action=node.get("name", kind), source="derived" if fixed else "synthesized",
            reward="maximum", maximum=str(cost) if cost is not None else None,
            lemma=node.get("lemma"), leaves=[first, len(report.leaves)]))
        return cost

    if cfg["domain"].get("components"):
        fields(tree, ["kind", "minimum", "bound", "next"])
        # Every nonempty normalized component contains a variable. It
        # occurs with both signs and survives (1,1) elimination, hence
        # the component has >=3 distinct clause instances. For sizes
        # a,b >= 3, (q^a+q^b)/q^(a+b) <= 2/q^3. Grouping two parts at
        # a time proves the same bound for any number of components.
        upper = 2*report.q**-3
        require(tree["kind"] == "components" and tree["minimum"] == 3 and
                tree["bound"] == str(upper) and upper <= 1, "wrong component induction")
        report.nodes += 1
        report.extra["normalization"].append("sum independent incidence components before dispatch")
        report.leaf(["disconnected"], "components", upper, minimum=3,
                    recovery="union of assignments on disjoint variables")
        connected = visit(tree["next"], root, 0, ["connected"], cfg.get("fixed"))
        return None if connected is None else max(upper, connected)
    price = visit(tree, root, 0, [], cfg.get("fixed"))
    if cfg["measure"] == TRIPLES:
        from .triples import fixed_interval
        fixed_interval(report)
    return price
