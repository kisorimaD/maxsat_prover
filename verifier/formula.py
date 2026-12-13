"""Formula snapshots for the weighted format; clause IDs are never alpha-renamed."""

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Clause:
    id: int
    literals: tuple
    tails: tuple
    weight: object


@dataclass(frozen=True)
class Formula:
    next_id: int
    clauses: tuple


def require_fields(value, fields, what):
    if not isinstance(value, dict) or set(value) != fields:
        raise ValueError(f"invalid {what} fields")


def is_id(value):
    return type(value) is int and value > 0


def is_literal(value):
    return type(value) is int and value != 0


def parse_weight(value):
    """Use exact integers and a structural AST; no weight valuation is sampled."""
    if not isinstance(value, dict) or len(value) != 1:
        raise ValueError("invalid weight expression")
    op, args = next(iter(value.items()))
    if op == "integer":
        if not isinstance(args, str) or re.fullmatch(r"0|[1-9][0-9]*", args) is None:
            raise ValueError("weight constant must be a nonnegative decimal string")
        # Chunked conversion also supports constants past Python's decimal digit limit.
        result = 0
        for start in range(0, len(args), 9):
            chunk = args[start:start + 9]
            result = result * 10 ** len(chunk) + int(chunk)
        return result
    if op == "input" and is_id(args):
        return (op, args)
    if (op in ("sum", "min", "max") and isinstance(args, list) and
            (len(args) >= 2 if op == "sum" else len(args) == 2)):
        return (op, *map(parse_weight, args))
    raise ValueError("unknown or malformed weight operation")


def parse_formula(value):
    require_fields(value, {"next_id", "clauses"}, "weighted formula")
    next_id = value["next_id"]
    if not is_id(next_id) or not isinstance(value["clauses"], list):
        raise ValueError("invalid weighted formula header")
    result = []
    tail_kinds = {}
    for raw in value["clauses"]:
        require_fields(raw, {"id", "literals", "tails", "weight"}, "weighted clause")
        cid, literals, raw_tails = raw["id"], raw["literals"], raw["tails"]
        if (not is_id(cid) or cid >= next_id or not isinstance(literals, list) or
                not all(map(is_literal, literals)) or not isinstance(raw_tails, list)):
            raise ValueError("invalid weighted clause")
        tails = []
        for entry in raw_tails:
            require_fields(entry, {"id", "kind"}, "weighted tail")
            tid, kind = entry["id"], entry["kind"]
            if not is_id(tid) or kind not in ("any", "nonempty"):
                raise ValueError("invalid weighted tail")
            if tail_kinds.setdefault(tid, kind) != kind:
                raise ValueError("inconsistent kind for an opaque tail")
            tails.append((tid, kind))
        if len(set(tails)) != len(tails):
            raise ValueError("duplicate tail in a clause")
        result.append(Clause(cid, tuple(literals), tuple(sorted(tails)), parse_weight(raw["weight"])))
    if len({clause.id for clause in result}) != len(result):
        raise ValueError("duplicate weighted clause ID")
    return Formula(next_id, tuple(sorted(result, key=lambda clause: clause.id)))


def input_formula(literal_lists):
    clauses = tuple(Clause(i, tuple(sorted(literals)), ((i, "any"),), ("input", i))
                    for i, literals in enumerate(literal_lists, 1))
    return Formula(len(clauses) + 1, clauses)
