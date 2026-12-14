"""Replay a certificate, then serve a local explorer or export standalone HTML."""
import argparse
from fractions import Fraction
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path

from verifier.check import FORMAT, WeightedChecker, check_certificate, unique_json_object
from verifier.v2 import PRIORITY_PROFILE, PROFILES, STRICT, rational, verify
from verifier.v2.weighted_dispatch import price
from visualizer.execution import examples, execution

ROOT = Path(__file__).resolve().parent
ASSETS = ROOT / "visualizer"
DEFAULT = ROOT / "obj/priority/proof.jsonl"


def loads(data):
    return json.loads(data, object_pairs_hook=unique_json_object)


def legacy(header, lines):
    proof = header
    if "case_count" in header:
        cases = list(map(loads, lines[1:]))
        count = header.pop("case_count")
        if type(count) is not int or count != len(cases):
            raise ValueError("invalid v1 JSONL header or case count")
        proof = {**header, "cases": cases}
    elif len(lines) > 1:
        raise ValueError("unexpected data after v1 certificate")
    checker = check_certificate(proof)
    report = dict(profile=checker.profile, nodes=checker.nodes, inspections=checker.inspections,
                  open=0, status="conditional", q=str(checker.target), lemmas=[dict(
                      id="matching-v1", scope="Residual (2,1) singletons",
                      statement="Weighted edge cover with penalties via maximum weighted matching.",
                      nodes=["terminal"])])
    return report, proof["cases"]


def target_value(q):
    if isinstance(q, list):
        return rational(q)
    return "sqrt2" if q == "sqrt2" else Fraction(q)


def strategies(report, cases, nodes):
    """Expand inspection paths, retaining strategy DAG references for the browser."""
    rows = []
    checker = WeightedChecker(target_value(report["q"]))

    def drops(step):
        if step["kind"] == "call":
            yield 0
        for alt in step.get("alternatives", []):
            if "child" in alt:
                child, decrease = nodes[alt["child"]], -alt["powers"][0]
            else:
                child, decrease = alt["proof"], alt["decrease"]
            for d in drops(child):
                yield decrease + d

    def visit(family, edge, path):
        if "child" in edge:
            node = nodes[edge["child"]]
        else:
            node = edge.get("coverage", edge)
            if "proof" in node:
                node = node["proof"]
        if node["kind"] == "inspect":
            for child in node["children"]:
                visit(family, child, path + [[node["clause"], child["choice"]]])
            return

        rows.append(dict(family=family, path=path, drops=list(drops(node)), node=node.get("id", node)))

    for case in cases:
        path = []
        if "placements" in case:
            path.append([0, {k: case[k] for k in ("neighbor_positive", "placements")}])
        visit(case["family"], case, path)
    for vector in STRICT:
        rows.append(dict(family="strict", drops=vector, path=[]))
    for row in rows:
        a, b = checker.weight(row["drops"])
        row.update(cost=float(a + b * 2**.5), exact=f"{a} + {b}√2" if b else str(a))
    return dict(view="strategies", rows=rows, nodes=nodes)


def priority(header, records, costs):
    bases = tuple(rational(header["bases"][k]) for k in "qABCUV")
    branches = []
    for row in records:
        if row["kind"] != "branch":
            continue
        cost = costs[row["id"]]
        terms = [price(bases, tuple(e["powers"])) for e in row["effects"]]
        branches.append(dict(row, cost=float(cost), exact=str(cost), slack=float(1-cost),
                             terms=list(map(float, terms))))
    # Sort before conversion to browser numbers can turn close costs into ties.
    branches.sort(key=lambda r: costs[r["id"]], reverse=True)
    return dict(view="priority", rows=branches, policy=header["policy"]["nodes"],
                runs=examples() if (ROOT / "maxsat_prover").is_file() else [],
                checks=[r for r in records if r["kind"] in ("induction", "supports")],
                decisions=[r for r in records if r["kind"] == "decision"])


def explore(data):
    if not data.strip():
        raise ValueError("empty certificate")
    lines = data.splitlines()
    try:
        header = loads(lines[0])
    except json.JSONDecodeError:
        header = loads(data)  # indented v1 JSON
        lines = [data]
    if not isinstance(header, dict):
        raise ValueError("expected a certificate header")
    profile = header.get("profile")
    if header.get("format") == FORMAT:
        report, cases = legacy(header, lines)
        model = strategies(report, cases, {})
    elif profile in PROFILES:
        report, costs = verify(lines, profile)
        records = list(map(loads, lines[1:-1]))
        if profile == PRIORITY_PROFILE:
            model = priority(header, records, costs)
        elif profile.startswith("weighted-"):
            nodes = {r["id"]: r for r in records}
            root = nodes[loads(lines[-1])["child"]]
            model = strategies(report, root["cases"], nodes)
        else:
            model = dict(view="records", rows=records, header=header)
    else:
        raise ValueError("expected a Weighted MaxSAT v1 or local-proof-v2 certificate")
    target = target_value(report["q"])
    return dict(model, report=report, q="√2" if target == "sqrt2" else str(float(target)),
                target=str(target))


def encode(model):
    # Preserve exact rational pairs and large IDs independently of JS number limits.
    def safe(x):
        if isinstance(x, dict):
            return {k: safe(v) for k, v in x.items()}
        if isinstance(x, (list, tuple)):
            return [safe(v) for v in x]
        return str(x) if type(x) is int and abs(x) >= 2**53 else x
    return json.dumps(safe(model), separators=(",", ":"), allow_nan=False).replace("<", r"\u003c")


def page(model, interactive=False):
    def read(name):
        return (ASSETS / name).read_text(encoding="utf-8")
    return (read("index.html").replace("/*style*/", read("style.css"))
            .replace("/*script*/", read("graphs.js") + "\n" + read("app.js"))
            .replace("/*data*/", encode(dict(model, interactive=interactive))))


class Viewer(BaseHTTPRequestHandler):
    def send(self, code, body, mime):
        data = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", mime + "; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("X-Frame-Options", "DENY")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if self.path != "/" or self.headers.get("Host") != self.server.host:
            return self.send_error(404)
        self.send(200, self.server.page, "text/html")

    def do_POST(self):
        if (self.path not in ("/verify", "/execute") or self.headers.get("Host") != self.server.host
                or self.headers.get("Origin") != "http://" + self.server.host):
            return self.send_error(403)
        try:
            size = int(self.headers.get("Content-Length", "0"))
            if not 0 < size <= 32 * 1024**2:
                raise ValueError("expected 1 byte to 32 MiB")
            data = self.rfile.read(size).decode("utf-8")
            result = encode(execution(data) if self.path == "/execute" else explore(data))
        except (OSError, ValueError, KeyError, TypeError, RecursionError, ArithmeticError, IndexError) as error:
            return self.send(400, str(error)[:500], "text/plain")
        self.send(200, result, "application/json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=DEFAULT)
    parser.add_argument("--html", type=Path, help="write standalone HTML and exit")
    parser.add_argument("--wcnf", type=Path, help="show this all-soft WCNF first in the execution tree")
    parser.add_argument("--port", type=int, default=0, help="loopback port (default: automatic)")
    args = parser.parse_args()
    if args.certificate == DEFAULT and not DEFAULT.exists():
        parser.error("run make visualize to generate the priority certificate")
    try:
        model = explore(args.certificate.read_text(encoding="utf-8"))
        model["filename"] = args.certificate.name
        if args.wcnf:
            if model["view"] != "priority":
                parser.error("--wcnf requires weighted-priority-v2")
            nodes = execution(args.wcnf.read_text(encoding="utf-8"))
            model["runs"].insert(0, dict(name=args.wcnf.name, nodes=nodes))
        if args.html:
            if args.html.resolve() in {p.resolve() for p in (args.certificate, args.wcnf) if p}:
                parser.error("HTML output must be separate from inputs")
            args.html.write_text(page(model), encoding="utf-8")
            print(args.html.resolve().as_uri())
            return
        with ThreadingHTTPServer(("127.0.0.1", args.port), Viewer) as server:
            server.host = f"127.0.0.1:{server.server_port}"
            server.page = page(model, interactive=True)
            print(f"http://{server.host}/  (Ctrl+C to stop)", flush=True)
            server.serve_forever()
    except KeyboardInterrupt:
        pass
    except (OSError, ValueError, KeyError, TypeError, RecursionError, ArithmeticError, IndexError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
