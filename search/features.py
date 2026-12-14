"""Observable feature grammar. Unproved atoms are restricted to ranking."""

from dataclasses import dataclass

from priority.solve import fields


@dataclass(frozen=True)
class Feature:
    predicate: str
    low: int
    high: int
    operation: str = "count"
    cap: int = 1

    def evaluate(self, f):
        occ, vs = fields(f)

        def degree(x):
            return len(occ[x]) + len(occ[-x])

        def test(x):
            ids = occ[x] + occ[-x]
            values = {
                "degree": [degree(x)],
                "majority": [len(occ[x])],
                "minority": [len(occ[-x])],
                "rare-width": [len(f[i][0]) for i in occ[-x]],
                "binary-contacts": [sum(len(f[i][0]) == 2 for i in ids)],
                "neighbour-degree": [degree(v) for i in ids for v in f[i][0] if abs(v) != abs(x)],
            }
            return any(self.low <= v <= self.high for v in values[self.predicate])

        n = sum(test(x) for x in vs)
        if self.operation == "exists":
            return int(n > 0)
        if self.operation == "count":
            return n
        if self.operation == "capped_count" and self.cap > 0:
            return min(self.cap, n)
        raise ValueError("invalid feature")

    def proof_scope(self):
        # Only the existing degree counters and the C indicator have
        # registered cleanup, root and induction proofs.
        if self.predicate == "degree" and self.low == self.high:
            if self.operation == "count" and self.low in (3, 4):
                return "weighted-priority-v2"
            if self.operation == "exists" and self.low == 3:
                return "weighted-priority-v2"
        return "ranking-only"


def grammar():
    for name in ("degree", "majority", "minority", "rare-width", "binary-contacts", "neighbour-degree"):
        for n in range(1, 6):
            for op in ("count", "exists", "capped_count"):
                yield Feature(name, n, n, op, 2)
