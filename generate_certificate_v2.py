"""Run the C++ search, replay its result, then publish it atomically."""

import argparse
from pathlib import Path
import subprocess
import sys

from verifier.v2 import PROFILE, PROFILES, verify
from verify_certificate_v2 import publish


def main():
    parser = argparse.ArgumentParser(prog="maxsat_prover generate-v2", description=__doc__)
    parser.add_argument("--profile", choices=PROFILES, default=PROFILE)
    parser.add_argument("--target", required=True)
    parser.add_argument("--depth", type=int, choices=range(4), default=3)
    parser.add_argument("--inspections", type=int, choices=range(4), default=2)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--unresolved", type=Path)
    args = parser.parse_args(sys.argv[2:])
    if args.out and args.unresolved and args.out.resolve() == args.unresolved.resolve():
        parser.error("unresolved log must be separate from certificate")
    batch = subprocess.run([sys.argv[1], "_v2-worker", args.target, str(args.depth),
                            str(args.inspections), args.profile], capture_output=True)
    if batch.returncode:
        if args.unresolved and batch.stderr.startswith(b"{"):
            publish(args.unresolved, batch.stderr)
        else:
            sys.stderr.buffer.write(batch.stderr)
        print("status=incomplete origin=derived", file=sys.stderr)
        return 1
    report, _ = verify(batch.stdout.splitlines(), args.profile)
    if args.unresolved:
        publish(args.unresolved, b"")
    if args.out:
        publish(args.out, batch.stdout)
    else:
        sys.stdout.buffer.write(batch.stdout)
    print(f'status={report["status"]} origin={report["origin"]} nodes={report["nodes"]}', file=sys.stderr)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"status=incomplete origin=derived error={error}")
