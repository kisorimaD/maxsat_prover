"""Entry point installed as recheck.py in a standalone synthesis archive."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def recheck(root, complete):
    manifest = json.loads((root/"manifest.json").read_text(encoding="utf-8"))
    for name, checksum in manifest["files"].items():
        if sha256((root/name).read_bytes()).hexdigest() != checksum:
            raise ValueError(f"Different or damaged file {name}")
    print(f'Checked {len(manifest["files"])} file checksums', flush=True)
    tested = 0
    for name, entry in manifest["experiments"].items():
        if not (complete or entry["quick"]):
            continue
        folder = root/name
        expected = entry["expected"]
        cmd = [sys.executable, "-B", "-E", "-S", str(root/"verify_certificate_v3.py"),
               str(folder/entry["stream"]), "--profile", expected["profile"],
               "--config", str(folder/"config.json"), "--summary"]
        if complete and entry["trials"]:
            cmd.extend(["--trials", str(folder)])
        proc = subprocess.run(cmd, cwd=root, capture_output=True, encoding="utf-8")
        if proc.returncode != int(expected["status"] == "incomplete"):
            raise ValueError(f"{name}: unexpected verifier exit {proc.returncode} {proc.stderr}")
        actual = json.loads(proc.stderr if proc.returncode else proc.stdout)
        if "error" in actual:
            raise ValueError(f"{name}: {actual['error']}")
        for key, value in expected.items():
            if key not in actual or actual[key] != value:
                raise ValueError(f"{name}: unexpected {key}")
        if complete and entry["trials"] and not actual["trials"]["programs"]:
            raise ValueError(f"{name}: missing trial catalogue")
        tested += 1
        if not name.startswith("ablation/") or tested % 50 == 0:
            print(tested, name, actual["status"], actual["scope"], "open =", actual["open"], flush=True)
    if not tested:
        raise ValueError("No experiments selected")
    print(f"Replayed {tested} certificates with the documented status and bound.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="include all finite experiments, ablations and trial ledgers")
    args = parser.parse_args()
    recheck(Path(__file__).resolve().parent, args.all)
