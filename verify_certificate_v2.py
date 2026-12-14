"""Check an untrusted JSONL certificate against a locally selected profile."""

import argparse
import json
import os
from pathlib import Path
import resource
import sys
import tempfile
import time

from verifier.v2 import PROFILE, PROFILES, verify


def publish(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(data)
            tmp.close()
            os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--profile", default=PROFILE, choices=PROFILES)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.report and args.report.resolve() == args.certificate.resolve():
        parser.error("report must be separate from certificate")
    start = time.monotonic()
    try:
        with args.certificate.open(encoding="utf-8") as stream:
            report, _ = verify(stream, args.profile)
        code = 0
    except (ValueError, RecursionError, OSError) as exc:
        report = dict(profile=args.profile, origin="replay", status="incomplete", error=str(exc))
        code = 1
    report.update(seconds=time.monotonic() - start, peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    data = json.dumps(report, indent=2) + "\n"
    if args.report:
        publish(args.report, data.encode())
    print(data, end="", file=sys.stderr if code else sys.stdout)
    return code


if __name__ == "__main__":
    sys.exit(main())
