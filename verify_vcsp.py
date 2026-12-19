"""Verify standalone VCSP artifacts without loading search or numerical packages."""

import argparse
import json
import sys

from vcsp.core import PROFILES, read
from verifier.vcsp.dispatch import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--task", help="require exactly this declarative input language")
    target.add_argument("--policy", choices=PROFILES, help="require a policy for this profile")
    args = parser.parse_args()
    try:
        if args.task:
            from verifier.vcsp.task import replay

            report = replay(read(args.certificate), read(args.task))
        else:
            report = verify(read(args.certificate), args.policy)
    except (
        ValueError,
        KeyError,
        TypeError,
        AttributeError,
        IndexError,
        OSError,
        ArithmeticError,
        RecursionError,
    ) as e:
        print(json.dumps({"status": "incomplete", "error": str(e)}))
        return 1
    print(json.dumps(report, sort_keys=True))
    return int(report["status"] != "verified")


if __name__ == "__main__":
    sys.exit(main())
