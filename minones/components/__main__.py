"""Small-instance component tests with exponential DPLL or DIMACS counter export."""

import argparse
import json
from pathlib import Path

from verifier.v2 import COMPONENTS_PROFILE, verify

from ..solve import read_cnf
from .sat_leaf import encode
from .solver import solve


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("input", type=Path)
    parser.add_argument("k", type=int)
    parser.add_argument("--dimacs", action="store_true")
    args = parser.parse_args()
    lines = args.proof.read_bytes().splitlines()
    verify(lines, COMPONENTS_PROFILE)
    formula = read_cnf(args.input)
    if args.dimacs:
        for line in encode(formula, args.k).dimacs():
            print(line)
    else:
        ans = solve(formula, args.k, json.loads(lines[1])["proof"]["weights"])
        print(json.dumps(None if ans is None else dict(true=sorted(ans), remaining=args.k - len(ans))))


if __name__ == "__main__":
    main()
