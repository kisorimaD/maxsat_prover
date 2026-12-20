"""Optional differential checks against a neighbouring weighted_maxsat_np checkout."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "weighted_maxsat_np/weighted"
if not REFERENCE.is_dir():
    REFERENCE = ROOT.parent / "weighted_maxsat_np/weighted"
sys.path.insert(0, str(REFERENCE))
import check_priority
import priority as reference
import verify as reference_tests

# Import the repository solver after the external modules have bound
# their own references. The production paths never import these modules.
sys.path.pop(0)
sys.path.insert(0, str(ROOT))
del sys.modules["priority"]
from priority.solve import Solver, features


def main():
    rng = Random(356)
    stats = Counter()
    plans = Counter()
    count = 0

    def inputs():
        for expected, bodies in check_priority.targets():
            yield [(row, reference_tests.weight(rng)) for row in bodies]
        for _ in range(600):
            types = rng.choice([[(2, 1, False)], [(2, 1, True), (2, 2, False)],
                                [(3, 1, False), (2, 2, False)], [(3, 2, False), (4, 1, True)],
                                [(3, 3, False), (5, 1, False)], [(3, 1, True), (2, 1, False)]])
            yield [(c, reference_tests.weight(rng)) for c in
                   reference_tests.regular(rng, rng.randrange(5, 15), types)]

    with Solver() as solver:
        for rows in inputs():
            count += 1
            paid, clean = reference.old.clean(reference.base.normalize(rows), stats)
            actual = solver.clean(rows)
            assert actual == (paid, clean), (rows, actual, paid, clean, solver.last)
            m, top, triples, fours, units = reference.forest.profile(clean)
            expect = ((m, 0, 2*triples+fours, 0, 0, units) if top >= 5 else
                      (m, triples, fours, int(triples != 0), units, 0))
            assert features(clean) == expect, (rows, solver.last)
            if m > 6:
                original = reference.first_step(clean, stats) or ("cover", [])
                plan = solver.step(clean)
                assert plan == original, (rows, plan, original, solver.last)
                plans[plan[0]] += 1
            if count <= 200 and len(reference.base.oriented(reference.base.incidence(clean))) <= 12:
                assert solver.optimum(rows) == reference.optimum(rows), (rows, solver.last)
    print("Matched cleaned states, features and dispatch on", count, "inputs", dict(plans))
    baseline = json.loads((ROOT / "tests/fixtures/priority/reference.json").read_text())
    for name, value in check_priority.audit.inequalities().items():
        assert baseline[name]["reference"] == [value.numerator, value.denominator], name


if __name__ == "__main__":
    main()
