"""Independent v3 replay. This package never imports the synthesizer or optimizer."""
from fractions import Fraction

from synthesis.language import (FORMAT, language, registry, WEIGHTED, digest, encode, fields,
                                normalize, read_json, require)


class Report:
    def __init__(self, config):
        self.config = config
        self.q = Fraction(config["target"])
        self.nodes = self.inspections = 0
        self.leaves = []
        self.remaining = []
        self.manual = []
        self.manual_extra = 0
        self.fixed_subtrees = [[]] if "imported" in config else []
        self.deps = {}
        self.extra = {}

    def open_node(self, node, path):
        fields(node, ["kind", "reason", "details"])
        require(node["kind"] == "open" and type(node["reason"]) is str and type(node["details"]) is dict,
                "malformed open obligation")
        reason = node["reason"]
        remedy = {
            "no-admissible-action": "expose another neighbour or expand the action catalogue",
            "uncovered-row": "inspect an alias or allow more pins for this row",
            "state-limit": "resume with more states",
            "timeout": "resume with a longer time limit",
            "memory-limit": "resume with a larger address-space limit",
            "incidence-limit": "resume with a higher incidence limit",
            "missing-lemma": "prove the implication or enable its registered lemma",
            "missing-implication": "prove the stated contact implication for this order",
            "fixed-system-budget": "refine the fixed system or relax the target",
            "short-system-budget": "refine the joint width cases or relax the target",
            "measure-induction": "choose a target compatible with the induction inequality",
        }.get(reason, "review the outstanding condition on this path")
        self.remaining.append(dict(path=path, reason=reason, details=node["details"], next=remedy))
        return None

    def leaf(self, path, action, cost, lemmas=(), **details):
        for lemma in lemmas:
            require(lemma in self.config["lemmas"], "unregistered lemma")
            self.deps.setdefault(lemma, []).append(path)
        manual = path in self.manual or any(path[:len(p)] == p for p in self.fixed_subtrees)
        self.leaves.append(dict(path=path, action=action, cost=str(cost), lemmas=list(lemmas),
                                source="derived" if manual else "synthesized", **details))
        if cost > 1:
            self.remaining.append(dict(path=path, reason="expensive", cost=str(cost), action=action,
                                       details=details, next="refine the observed class or compare other centres"))
        return cost

    def finish(self, tree, price):
        cfg = self.config
        kind = cfg["domain"]["kind"]
        origin = "derived" if "fixed" in cfg or "imported" in cfg else "synthesized"
        manual_nodes = len(self.manual)+self.manual_extra
        if "imported" in cfg:
            self.manual = [[]]
            manual_nodes = self.nodes
            for entry in self.extra.get("dispatch", []):
                entry["source"] = "derived"
        status = "incomplete" if self.remaining else "conditional" if self.deps else "verified"
        result = dict(profile=cfg["profile"], origin=origin, status=status,
                      scope={"template": "family", "finite": "bench", "symbolic": "all-inputs",
                             "priority": "all-inputs", "coupled": "family"}[kind],
                      domain=cfg["domain"], q=cfg["target"], measure=cfg["measure"],
                      nodes=self.nodes, inspections=self.inspections,
                      maximum=None if price is None else str(price),
                      leaves=self.leaves, open=len(self.remaining), obligations=self.remaining,
                      manual=self.manual, manual_nodes=manual_nodes,
                      manual_fraction=str(Fraction(manual_nodes, max(1, self.nodes))),
                      tree_sha256=digest(tree), config_sha256=digest(cfg),
                      lemmas=[dict(id=k, nodes=v, **registry(kind)[k]) for k, v in self.deps.items()])
        result.update(self.extra)
        if kind == "symbolic":
            result["full_synthesis"] = not manual_nodes and not self.remaining
        return result


def verify(lines, profile=WEIGHTED, *, expected=None, trials=None):
    """Malformed proof objects are rejected with a uniform public exception."""
    try:
        return _verify(lines, profile, expected, trials)
    except (KeyError, TypeError, IndexError, AttributeError, ArithmeticError, RecursionError) as exc:
        raise ValueError(f"malformed proof or transition: {exc}") from exc


def _verify(lines, profile, expected, trials):
    it = iter(lines)
    header, row, end = [read_json(next(it, "null")) for _ in range(3)]
    require(next(it, None) is None, "data after root")
    fields(header, ["kind", "profile", "format", "config", "language", "registry"])
    require(header["kind"] == "header" and header["profile"] == profile and header["format"] == FORMAT,
            "wrong profile or format")
    cfg = normalize(header["config"])
    require(encode(cfg) == encode(header["config"]) and cfg["profile"] == profile, "noncanonical config")
    if expected is not None:
        require(encode(cfg) == encode(normalize(expected)), "certificate for a different experiment")
    require(header["language"] == digest(language(cfg)) and header["registry"] == digest(registry(cfg["domain"]["kind"])),
            "unsupported language or lemma registry")
    fields(row, ["kind", "tree"])
    fields(end, ["kind", "sha256"])
    require(row["kind"] == "strategy" and end["kind"] == "root", "invalid record order")
    report = Report(cfg)
    tree = row["tree"]
    kind = cfg["domain"]["kind"]
    if "imported" in cfg:
        require(digest(tree) == cfg["imported"], "changed imported tree")
    if tree.get("kind") == "open":
        report.nodes += 1
        price = report.open_node(tree, [])
    elif kind == "template":
        from .local import template
        price = template(tree, report)
    elif kind == "symbolic":
        from .symbolic import replay
        price = replay(tree, report)
    elif kind == "finite":
        from .finite import replay
        price = replay(tree, report)
    elif kind == "coupled":
        from .coupled import replay
        price = replay(tree, report)
    else:
        from .priority import replay
        price = replay(tree, report)
    require(end["sha256"] == digest([header, row]), "result checksum mismatch")
    if trials is not None:
        require(kind == "priority" and not report.remaining, "trial audit requires a complete Priority policy")
        from .trials import audit
        report.extra["trials"] = audit(tree, cfg, trials)
    return report.finish(tree, price)
