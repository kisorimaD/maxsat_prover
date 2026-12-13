import argparse
import json
import sys

from verifier.check import VerificationError, load_and_check


def main():
    parser = argparse.ArgumentParser(description="Check a Weighted MaxSAT certificate")
    parser.add_argument("filename", nargs="?", default="proof_tree.json")
    parser.add_argument("assumptions_file", nargs="?", default="verification_assumptions.json")
    args = parser.parse_args()
    try:
        checker = load_and_check(args.filename)
        with open(args.assumptions_file, "w", encoding="utf-8") as stream:
            json.dump(checker.assumptions, stream)
    except (OSError, TypeError, RecursionError, VerificationError) as error:
        print(f"REJECT: {error}", file=sys.stderr)
        return 1
    a, b = checker.max_weight
    weight = str(a) if not b else f"{a}+{b}*sqrt2"
    print(f"ACCEPT WEIGHTED PROFILE {checker.profile}")
    print(f"q={checker.target}, templates={len(checker.vectors) - 2}, nodes={checker.nodes}, "
          f"inspections={checker.inspections}, imports=0, max_weight={weight}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
