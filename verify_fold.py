"""Check an exported fold catalog or a concrete two-tail certificate."""

import argparse
import json
from pathlib import Path
import sys

from verifier.check import unique_json_object
from verifier.v2.fold import check_catalog, check_two_tail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--two-tails", action="store_true")
    args = parser.parse_args()
    try:
        data = json.loads(args.path.read_text(), object_pairs_hook=unique_json_object)
        if args.two_tails:
            check_two_tail(data)
            print("Verified all four tail assignments")
        else:
            count, strict = check_catalog(data)
            print(f"Verified {count} templates and {strict} strict reductions")
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"Fold verification failed: {error}")


if __name__ == "__main__":
    main()
