"""Run the C++ search, replay its result, then publish it atomically."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

from verifier.v2 import PROFILE, PROFILES, PRIORITY_PROFILE, MINONES_PROFILE, SIGNED_PROFILE, COMPONENTS_PROFILE, verify
from verify_certificate_v2 import publish


def main():
    parser = argparse.ArgumentParser(prog="maxsat_prover generate-v2", description=__doc__)
    parser.add_argument("--profile", choices=PROFILES, default=PROFILE)
    parser.add_argument("--target", required=True)
    parser.add_argument("--tau", type=Fraction)
    parser.add_argument("--policy", type=Path)
    parser.add_argument("--depth", type=int, choices=range(4), default=3)
    parser.add_argument("--inspections", type=int, choices=range(4), default=2)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--terminal-out", type=Path)
    parser.add_argument("--unresolved", type=Path)
    args = parser.parse_args(sys.argv[2:])
    if args.out and args.unresolved and args.out.resolve() == args.unresolved.resolve():
        parser.error("unresolved log must be separate from certificate")
    if args.terminal_out:
        if args.profile != MINONES_PROFILE:
            parser.error("--terminal-out requires minones-v2")
        if any(path and path.resolve() == args.terminal_out.resolve() for path in (args.out, args.unresolved)):
            parser.error("terminal must have its own path")
    if args.tau is not None and args.profile!=SIGNED_PROFILE:
        parser.error("--tau requires signed-conditions-v2")
    if args.profile in (SIGNED_PROFILE, COMPONENTS_PROFILE):
        from search.driver import experiment, stream
        if args.policy:
            parser.error("this experiment uses a fixed policy")
        if args.profile==SIGNED_PROFILE:
            from search.signed import generate
            if args.tau is not None and args.tau<=0:
                parser.error("tau must be positive")
            proof=generate(args.tau or Fraction(3))
            proof["graph"]["q"]=str(Fraction(args.target))
        else:
            if Fraction(args.target)!=Fraction("2.308"):
                parser.error("component target must be 2.308")
            from search.components import generate
            proof=generate()
        data=stream(experiment(args.profile, proof))
    elif args.profile in (PRIORITY_PROFILE, MINONES_PROFILE):
        if args.profile == MINONES_PROFILE:
            from minones.generate import generate, PROFILE as POLICY
        else:
            from priority.generate import generate, POLICY
        policy = args.policy or POLICY
        if any(path and path.resolve() == policy.resolve() for path in (args.out, args.unresolved, args.terminal_out)):
            parser.error("output must be separate from the policy")
        rows = list(generate(sys.argv[1], args.target, policy))
        failures = []
        for row in rows:
            if row["kind"] in ("branch", "induction"):
                bounds = [row["cost"]] if row["kind"] == "branch" else row["checks"]
                if any(num > den for num, den in bounds):
                    failures.append(row)
        if failures:
            log = "".join(json.dumps(r) + "\n" for r in failures)
            if args.unresolved:
                publish(args.unresolved, log.encode())
            else:
                sys.stderr.write(log)
            print(f"status=incomplete origin=derived open={len(failures)}", file=sys.stderr)
            return 1
        data = "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows).encode()
    else:
        if args.policy:
            parser.error("--policy requires weighted-priority-v2 or minones-v2")
        batch = subprocess.run([sys.argv[1], "_v2-worker", args.target, str(args.depth),
                                str(args.inspections), args.profile], capture_output=True)
        if batch.returncode:
            if args.unresolved and batch.stderr.startswith(b"{"):
                publish(args.unresolved, batch.stderr)
            else:
                sys.stderr.buffer.write(batch.stderr)
            print("status=incomplete origin=derived", file=sys.stderr)
            return 1
        data = batch.stdout
    report, _ = verify(data.splitlines(), args.profile)
    if args.terminal_out:
        terminal = next(r for r in rows if r["kind"] == "repair")
        publish(args.terminal_out, (json.dumps(terminal, indent=2)+"\n").encode())
    if args.unresolved:
        publish(args.unresolved, b"")
    if args.out:
        publish(args.out, data)
    else:
        sys.stdout.buffer.write(data)
    print(f'status={report["status"]} origin={report["origin"]} nodes={report["nodes"]}', file=sys.stderr)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RecursionError, ZeroDivisionError, subprocess.CalledProcessError) as error:
        sys.exit(f"status=incomplete origin=derived error={error}")
