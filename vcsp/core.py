"""Exact Boolean cost functions. No arbitrary 'large enough' hard penalty."""

import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path

PROFILES = ("weighted", "signed", "minones")
INF = float("inf")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fields(obj, *names):
    require(type(obj) is dict and set(obj) == set(names), f"expected fields {names}")


def integer(x, lo=0, hi=None):
    require(type(x) is int and x >= lo and (hi is None or x <= hi), f"invalid integer {x!r}")
    return x


def rational(x):
    require(type(x) in (str, int, Fraction), "expected exact rational")
    try:
        return Fraction(x)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc


def encoded(v):
    if v == INF:
        return None
    return int(v) if v == int(v) else str(v)


def price(x):
    return INF if x is None else rational(x)


def loads(data):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "repeated JSON key")
        return obj

    def reject(s):
        raise ValueError("encode rationals exactly: " + s)

    return json.loads(data, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)


def read(path):
    return loads(Path(path).read_text(encoding="utf-8"))


def literals(seq):
    require(
        isinstance(seq, (list, tuple)) and all(type(v) is int and v for v in seq),
        "expected signed, nonzero variable identifiers",
    )
    return tuple(seq)


def assignments(variables):
    vs = tuple(variables)
    for bits in product((False, True), repeat=len(vs)):
        yield frozenset(x for x, b in zip(vs, bits) if b)


def truth(x, ones):
    return (abs(x) in ones) == (x > 0)


def total(values):
    value = 0
    for v in values:
        if v == INF:
            return INF
        value += v
    return value


@dataclass(frozen=True)
class Factor:
    """A penalty gate, or a dense table indexed little-endian by its arguments."""

    op: str
    args: tuple
    cost: object = INF

    def __post_init__(self):
        args = literals(self.args)
        object.__setattr__(self, "args", args)
        if self.op == "table":
            require(
                isinstance(self.cost, (tuple, list))
                and len(self.cost) == 1 << len(args)
                and len(set(map(abs, args))) == len(args),
                "invalid table shape",
            )
            object.__setattr__(self, "cost", tuple(INF if a == INF else price(a) for a in self.cost))
        else:
            require(self.op in ("or", "and"), "unknown gate")
            v = INF if self.cost == INF else price(self.cost)
            require(v > 0, "positive penalty expected")
            object.__setattr__(self, "cost", v)

    def at(self, ones):
        if self.op == "table":
            return self.cost[sum(truth(x, ones) << i for i, x in enumerate(self.args))]
        satisfied = any if self.op == "or" else all
        return 0 if satisfied(truth(x, ones) for x in self.args) else self.cost

    def data(self):
        cost = list(map(encoded, self.cost)) if self.op == "table" else encoded(self.cost)
        return [self.op, list(self.args), cost]

    def restrict(self, fixed):
        """Return (constant, optional factor) for a signed partial assignment."""
        args = tuple(x for x in self.args if x not in fixed and -x not in fixed)
        if args == self.args and args:
            return 0, self
        if not args:
            return self.at(fixed), None
        if self.op == "table":
            values = []
            for b in range(1 << len(args)):
                ones = fixed | {abs(x) for j, x in enumerate(args) if bool(b >> j & 1) == (x > 0)}
                values.append(self.at(ones))
            return 0, Factor(self.op, args, tuple(values))
        if self.op == "or" and any(x in fixed for x in self.args):
            return 0, None
        if self.op == "and" and any(-x in fixed for x in self.args):
            return self.cost, None
        return 0, Factor(self.op, args, self.cost)


class Objective:
    """Common exact evaluator for Boolean costs, including explicit unary tables."""

    factors: tuple

    @property
    def variables(self):
        return frozenset(abs(x) for c in self.factors for x in c.args)

    def value(self, ones):
        return total(c.at(ones) for c in self.factors)

    def optimum(self):
        return min(
            ((self.value(ones), ones) for ones in assignments(sorted(self.variables))), key=lambda a: a[0]
        )


@dataclass(frozen=True)
class CostSum(Objective):
    factors: tuple


@dataclass(frozen=True)
class Formula(Objective):
    """One variable charge per free name, separate from the occurrence list.

    'ceiling' converts penalty back to reward at the root of a soft instance.
    All uses of absent free names can choose zero at no extra cost.
    """

    profile: str
    factors: tuple
    offset: object = 0
    ceiling: object = 0

    def __post_init__(self):
        require(self.profile in PROFILES, "unknown profile")
        require(all(isinstance(f, Factor) for f in self.factors), "expected factors")
        object.__setattr__(self, "factors", tuple(self.factors))
        object.__setattr__(self, "offset", INF if self.offset == INF else price(self.offset))
        object.__setattr__(self, "ceiling", rational(self.ceiling))

    def value(self, ones):
        charge = len(self.variables.intersection(ones)) if self.profile == "minones" else 0
        return total((self.offset, charge, total(c.at(ones) for c in self.factors)))

    def restrict(self, pins):
        pins = literals(pins)
        fixed = frozenset(pins)
        require(
            len(set(map(abs, pins))) == len(pins) and set(map(abs, pins)) <= self.variables,
            "pins must be distinct and free",
        )
        cost = [self.offset]
        if self.profile == "minones":
            cost.append(sum(x > 0 for x in fixed))
        rows = []
        for f in self.factors:
            v, row = f.restrict(fixed)
            cost.append(v)
            if row is not None:
                rows.append(row)
        return Formula(self.profile, tuple(rows), total(cost), self.ceiling)

    def answer(self, ones, k=None):
        value = self.value(ones)
        if value == INF or (k is not None and value > integer(k)):
            return None
        result = {"true": sorted(self.variables.intersection(ones))}
        if self.profile == "minones":
            if k is not None:
                result["remaining"] = encoded(k - value)
            else:
                result["ones"] = encoded(value)
        else:
            result.update(penalty=encoded(value), reward=encoded(self.ceiling - value))
        return result

    def data(self):
        return {
            "format": "boolean-vcsp-1",
            "profile": self.profile,
            "offset": encoded(self.offset),
            "ceiling": encoded(self.ceiling),
            "factors": [f.data() for f in self.factors],
        }

    @classmethod
    def parse(cls, data):
        fields(data, "format", "profile", "offset", "ceiling", "factors")
        require(
            data["format"] == "boolean-vcsp-1" and type(data["factors"]) is list,
            "invalid VCSP version or factors",
        )
        return cls(
            data["profile"],
            tuple(Factor(*f) for f in data["factors"]),
            price(data["offset"]),
            rational(data["ceiling"]),
        )

    def native(self):
        """Reverse the adapter on the input language, retaining any constant shift."""
        require(self.offset != INF, "infeasible constant has no finite native offset")
        if self.profile == "minones":
            require(
                all(f.op == "or" and f.cost == INF and len(f.args) <= 3 for f in self.factors),
                "outside 3-CNF",
            )
            return self.offset, [f.args for f in self.factors]
        require(
            all(f.op in ("or", "and") and f.cost != INF and f.cost.denominator == 1 for f in self.factors),
            "outside soft language",
        )
        shift = self.ceiling - self.offset - sum(f.cost for f in self.factors if f.op == "or")
        rows = [
            (f.args, int(f.cost)) if f.op == "or" else (tuple(-v for v in f.args), -int(f.cost))
            for f in self.factors
        ]
        if self.profile == "weighted":
            require(all(w > 0 for _, w in rows), "AND in Weighted")
        return shift, rows


def convert(profile, rows, shift=0):
    """Native weighted/signed rows (literals, reward), or hard Min-Ones clauses."""
    if profile == "minones":
        factors = tuple(Factor("or", row) for row in rows)
        require(all(len(c.args) <= 3 for c in factors), "outside width three")
        return Formula(profile, factors, shift)
    gates = []
    ceiling = rational(shift)
    for row, w in rows:
        row = literals(row)
        require(type(w) is int and (w > 0 or profile == "signed"), "invalid input reward")
        if w > 0:
            ceiling += w
            gates.append(Factor("or", row, w))
        elif w < 0:
            gates.append(Factor("and", tuple(-x for x in row), -w))
    return Formula(profile, tuple(gates), 0, ceiling)


def load_instance(profile, path):
    """Read the repository's three native formats without loading solvers."""
    require(profile in PROFILES, "unknown input profile")
    text = Path(path).read_text(encoding="utf-8")
    if text.lstrip().startswith("{"):
        f = Formula.parse(loads(text))
        require(f.profile == profile, "embedded profile mismatch")
        return f
    expected = {"weighted": "wcnf", "signed": "gates", "minones": "cnf"}[profile]
    header = None
    rows, partial = [], []
    shift = 0
    for line in text.splitlines():
        parts = line.split()
        if not parts or parts[0] == "c":
            continue
        if parts[0] == "p":
            require(
                header is None and not rows and not partial and len(parts) == 4 and parts[1] == expected,
                f"expected p {expected} NUM_VARS NUM_ROWS",
            )
            header = tuple(integer(int(x)) for x in parts[2:])
            continue
        if profile == "minones":
            for x in map(int, parts):
                if x:
                    partial.append(x)
                else:
                    rows.append(tuple(partial))
                    partial.clear()
            continue
        gate = parts.pop(0) if profile == "signed" else "or"
        require(
            gate in ("and", "or") and len(parts) >= 2 and parts[-1] == "0",
            "expected positive reward and a terminated gate",
        )
        weight = integer(int(parts[0]), 1)
        body = literals(list(map(int, parts[1:-1])))
        if gate == "and":
            shift += weight
            weight, body = -weight, tuple(-x for x in body)
        rows.append((body, weight))
    require(not partial and (header is not None or profile == "weighted"), "missing terminator or header")
    f = convert(profile, rows, shift)
    if header is not None:
        require(
            len(f.factors) == header[1] and max(f.variables, default=0) <= header[0],
            "wrong size in input header",
        )
    return f
