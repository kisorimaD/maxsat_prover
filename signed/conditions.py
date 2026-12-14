# Adapted from the signed research implementation in weighted_maxsat_np.
"""Typed gate-to-signed reduction and witness recovery."""

from dataclasses import dataclass
from pathlib import Path

from . import frontier, solve


@dataclass(frozen=True)
class SignedReward:
    literals: tuple
    reward: int


@dataclass(frozen=True)
class Instance:
    shift: int
    clauses: tuple[SignedReward, ...]

    def rows(self):
        return [(c.literals, c.reward) for c in self.clauses]


def as_signed(gates):
    shift = 0
    f = []
    for op, w, c in gates:
        if type(w) is not int or w <= 0:
            raise ValueError("rewards must be positive integers")
        c = tuple(c)
        if any(type(x) is not int or not x for x in c):
            raise ValueError("invalid literal")
        if op == "and":
            shift += w
            f.append((tuple(-x for x in c), -w))
        elif op == "or":
            f.append((c, w))
        else:
            raise ValueError("expected or or and")
    return Instance(shift, tuple(SignedReward(*row) for row in f))


def assignment(gates, common=None):
    inst = as_signed(gates)
    oracle = solve.optimum if common is None else lambda f: frontier.optimum(f, common)
    score, ones = solve.assignment(inst.rows(), value_oracle=oracle)
    return score + inst.shift, ones


def read_gates(path):
    header = None
    gates = []
    for line in Path(path).read_text().splitlines():
        p = line.split()
        if not p or p[0] == "c":
            continue
        if p[0] == "p":
            if header or len(p) != 4 or p[1] != "gates":
                raise ValueError("expected p gates NUM_VARS NUM_GATES")
            header = tuple(map(int, p[2:]))
        else:
            if len(p) < 3 or p[-1] != "0":
                raise ValueError("expected OP WEIGHT LITERAL ... 0")
            gates.append((p[0], int(p[1]), tuple(map(int, p[2:-1]))))
    if (
        not header
        or header[0] < 0
        or len(gates) != header[1]
        or any(abs(v) > header[0] for _, _, c in gates for v in c)
    ):
        raise ValueError("invalid gates file")
    return gates
