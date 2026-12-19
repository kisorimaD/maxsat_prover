"""Run the standard-library checker in a clean process on a byte snapshot."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from .language import ROOT


def check(data, profile):
    """No optimizer, search history or C++ worker on the checker side."""
    with tempfile.TemporaryDirectory() as work:
        cert, result = Path(work)/"proof.jsonl", Path(work)/"verification.json"
        cert.write_bytes(data)
        proc = subprocess.run([sys.executable, "-E", "-S", ROOT/"verify_certificate_v3.py", cert,
                               "--profile", profile, "--report", result, "--summary"],
                              cwd=work, capture_output=True, text=True)
        if not result.exists():
            raise ValueError(f"verifier failed: {proc.stderr}")
        report = json.loads(result.read_text())
        if "error" in report or proc.returncode != int(report["status"] == "incomplete"):
            raise ValueError(f"candidate rejected: {proc.stderr}")
        return report
