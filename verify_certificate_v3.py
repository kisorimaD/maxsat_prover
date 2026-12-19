"""Verify a v3 proof using only the profile, standard library and proof stream."""
import argparse
import json
from pathlib import Path
import sys
import time

from synthesis.io import peak_kib, save
from synthesis.language import MINONES, WEIGHTED, read_json
from verifier.v3 import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--profile", default=WEIGHTED, choices=(WEIGHTED, MINONES))
    parser.add_argument("--config", type=Path, help="require the same domain, permissions, target and budgets")
    parser.add_argument("--trials", type=Path, help="also check a complete Priority trial directory")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--summary", action="store_true")
    args = parser.parse_args()
    inputs = [args.certificate, args.config]
    if args.trials:
        inputs += [args.trials/name for name in ("effects.jsonl", "trial-cleanups.jsonl")]
    if args.report and any(p and args.report.resolve() == p.resolve() for p in inputs):
        parser.error("report must be separate from inputs")
    start = time.monotonic()
    try:
        with args.certificate.open(encoding="utf-8") as stream:
            report = verify(stream, args.profile, expected=read_json(args.config.read_text()) if args.config else None,
                            trials=args.trials)
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, ArithmeticError,
            RecursionError, OSError) as exc:
        report = dict(profile=args.profile, origin="replay", status="incomplete", error=str(exc))
    report.update(seconds=time.monotonic()-start, peak_kib=peak_kib())
    if args.report:
        save(args.report, report)
    code = int(report["status"] == "incomplete")
    if args.summary:
        if "short_interval" in report:
            report["short_interval"].pop("gap")
        report = {k: v for k, v in report.items() if k in
                  ("profile", "status", "scope", "origin", "manual_fraction", "full_synthesis",
                   "config_sha256", "tree_sha256", "q", "fitted", "nodes", "open", "maximum",
                   "error", "seconds", "trials", "working_q", "short_scenarios", "short_interval",
                   "triple_interval", "attained_constraints")}
    print(json.dumps(report, indent=2), file=sys.stderr if code else sys.stdout)
    return code


if __name__ == "__main__":
    sys.exit(main())
