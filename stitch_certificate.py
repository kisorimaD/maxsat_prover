import argparse
import json
import sys

from verifier.check import FORMAT, PROFILES, unique_json_object


def assemble_certificate(input_file, output_file):
    with open(input_file, "r", encoding="utf-8") as stream:
        records = [json.loads(line, object_pairs_hook=unique_json_object)
                   for line in stream if line.strip()]
    if not records:
        raise ValueError("missing log header")
    header, *cases = records
    if (not isinstance(header, dict) or set(header) != {"format", "profile", "target", "case_count"} or
            header["format"] != FORMAT or header["profile"] not in PROFILES):
        raise ValueError("invalid Weighted MaxSAT log header")
    count = header.pop("case_count")
    if type(count) is not int or count < 1 or len(cases) != count:
        raise ValueError("incomplete or overlong certificate log")
    with open(output_file, "w", encoding="utf-8") as stream:
        json.dump({**header, "cases": cases}, stream, separators=(",", ":"), allow_nan=False)


def main():
    parser = argparse.ArgumentParser(description="Assemble a Weighted MaxSAT certificate log")
    parser.add_argument("input", nargs="?", default="pre_certificate.jsonl")
    parser.add_argument("output", nargs="?", default="proof_tree.json")
    args = parser.parse_args()
    try:
        assemble_certificate(args.input, args.output)
    except (OSError, ValueError, RecursionError) as error:
        print(f"certificate assembly failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
