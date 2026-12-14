"""Solve gates with a supplied, independently checked frontier certificate."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from verifier.v2 import SIGNED_PROFILE, verify

from .conditions import assignment, read_gates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("gates", type=Path)
    args = parser.parse_args()
    lines = args.proof.read_bytes().splitlines()
    report, _ = verify(lines, SIGNED_PROFILE)
    data = json.loads(lines[1])["proof"]
    common = {(row["pivots"], tuple(row["heads"])): row for row in data["local"]["common"]}
    gates = read_gates(args.gates)
    rewards = [w for op, w, c in gates if op == "or"]
    penalties = [w for op, w, c in gates if op == "and"]
    if rewards and penalties and Fraction(min(penalties), max(rewards)) < Fraction(report["tau"]):
        parser.error("instance penalty ratio is below the certified ratio")
    value, ones = assignment(gates, common)
    print(json.dumps(dict(value=value, true=sorted(ones))))


if __name__ == "__main__":
    main()
