"""Bounded v3 synthesis, independent replay and atomic publication."""
import argparse
from contextlib import contextmanager, nullcontext
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import resource
import signal
import sys
import tempfile
import time

from synthesis.io import peak_kib, publish, save, writer
from synthesis.replay import check
from synthesis.language import (FORMAT, TRIPLES, language, registry, ROOT, digest, encode,
                                normalize, read_json, require)
from .synthesis.core import Budget, DEFAULT_INCIDENCES, Plan, unresolved
from .synthesis.local import LocalSearch, Worker


def certificate(cfg, tree):
    header = dict(kind="header", format=FORMAT, profile=cfg["profile"], config=cfg,
                  language=digest(language(cfg)), registry=digest(registry(cfg["domain"]["kind"])))
    row = dict(kind="strategy", tree=tree)
    return ''.join(encode(r)+'\n' for r in
                   (header, row, dict(kind="root", sha256=digest([header, row])))).encode()


def with_components(cfg, plan):
    if not cfg["domain"].get("components") or plan.node["kind"] == "open":
        return plan
    ratio = 2/Fraction(cfg["target"])**3
    price = None if plan.price is None else max(ratio, plan.price)
    return Plan(price, plan.size+1, dict(kind="components", minimum=3,
                bound=str(ratio), next=plan.node), plan.observations)


def search(budget):
    kind = budget.config["domain"]["kind"]
    if kind == "finite":
        from .synthesis.finite import synthesize
        return synthesize(budget)
    if kind == "coupled":
        from .synthesis.coupled import synthesize
        return synthesize(budget)
    if kind == "priority":
        from .synthesis.joint import synthesize
        return synthesize(budget)
    with Worker() as worker:
        local = LocalSearch(budget, worker)
        if kind == "template":
            return local.materialize(local.template())
        from .synthesis.symbolic import Symbolic
        return with_components(budget.config, local.materialize(Symbolic(budget, local).run()))


def provenance(cfg, tree=None, refit=None):
    frozen = "fixed" in cfg
    kind = cfg["domain"]["kind"]
    priority = kind == "priority"
    compatibility = priority and cfg["domain"]["policy"] == "compatibility"
    source = "partial" if frozen or priority else "synthesized"
    if "imported" in cfg:
        source = "derived"
    result = dict(predicates="researcher catalogue", order=source if cfg["predicates"] or priority else "none",
                  thresholds=[dict(predicate=p, source="fixed" if len(p["values"]) == 1 else source)
                              for p in cfg["predicates"]],
                  selection=("template centre" if kind == "template" else "given coupled block"
                             if kind == "coupled" else "derived" if compatibility else source),
                  action="derived" if compatibility else source,
                  coefficients=("derived" if "imported" in cfg else "searched") if priority else "fixed",
                  terminals=cfg["terminals"], manual=cfg.get("fixed"), imported=cfg.get("imported"))
    if priority:
        result.update(fallback="weighted-priority-v2",
                      contact_order="derived" if "imported" in cfg else "synthesized")
        if cfg["domain"].get("marked"):
            result.update(five_order="derived" if "imported" in cfg else "synthesized")
    if refit:
        result.update(coefficients="searched", refit=refit)
    if not tree or tree["kind"] == "open" or kind not in ("symbolic", "finite", "priority"):
        return result
    result["decisions"] = []

    def collect(node, manual, path):
        fixed = "imported" in cfg or bool(manual and manual["kind"] not in ("hole", "local-hole"))
        origin = "derived" if fixed else "synthesized"
        if node["kind"] == "test":
            scope, name, op, threshold = node["test"]
            supplied = any(p["scope"] == scope and p["field"] == name and p["op"] == op
                           and p["values"] == [threshold] for p in cfg["predicates"])
            result["decisions"].append(dict(path=path, test=node["test"], order=origin,
                                            threshold="fixed" if supplied else origin))
            for side in ("yes", "no"):
                collect(node[side], (manual or {}).get(side), path+"/"+side)
        elif node["kind"] == "select":
            result["decisions"].append(dict(path=path, source=node["source"], by=node["by"], selection=origin))
            collect(node["next"], (manual or {}).get("next"), path+"/next")
        elif node["kind"] == "try":
            result["decisions"].append(dict(path=path, selection=origin, program=node["program"]))

    root = tree["tree"] if kind == "finite" else tree["extension"] if priority else tree
    if root["kind"] == "components":
        result.update(components="configured normalization")
        collect(root["next"], cfg.get("fixed"), "/next")
    else:
        collect(root, cfg.get("fixed"), "")
    return result


def source_hashes(kind):
    paths = ["synthesis/*.py", "search/synthesize.py", "search/synthesis/*.py",
             "verify_certificate_v3.py", "verifier/v3/*.py", "verifier/semantic.py",
             "verifier/formula.py", "verifier/v2/fold.py"]
    if kind in ("template", "symbolic"):
        paths += ["obj/local-worker", "search/local_worker.cpp", "src/residual_search.cpp",
                  "src/cnf.cpp", "src/group_cover.cpp", "src/block.cpp", "src/reductions.cpp",
                  "src/measure.cpp", "src/cert_json.cpp", "fold_synth.py", "include/block.h",
                  "include/cert_json.h", "include/cnf.h", "include/group_cover.h",
                  "include/residual_search.h", "include/cover_problem.h", "include/measure.h"]
    if kind in ("priority", "finite"):
        paths += ["fold_synth.py"]
    if kind == "finite":
        paths += ["obj/finite-worker", "search/finite_worker.cpp"]
    if kind == "priority":
        paths += ["priority/*.py", "profiles/weighted_priority.json", "search/optimize.py",
                  "maxsat_prover", "search/witness.py", "verifier/v2/*.py", "tests/fixtures/priority/*.wcnf"]
    if kind == "coupled":
        paths += ["search/coupled_model.py"]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for pattern in paths for p in sorted(ROOT.glob(pattern))}


class SearchTimeout(TimeoutError):
    pass


@contextmanager
def limits(seconds, memory_mib):
    """Only synthesis is timed. Always allow the independent verifier to finish."""
    def expired(signum, frame):
        raise SearchTimeout("synthesis deadline")

    if seconds is not None:
        require(math.isfinite(seconds) and seconds >= 0, "invalid deadline")
        if not seconds:
            raise SearchTimeout("zero time budget")
    if memory_mib is not None:
        require(memory_mib > 0, "invalid memory limit")
        original = resource.getrlimit(resource.RLIMIT_AS)
        allowed = memory_mib*1024**2
        if original[1] != resource.RLIM_INFINITY:
            allowed = min(allowed, original[1])
        # A limit below already mapped pages would let this process keep
        # running but make a new worker's dynamic loader fail before main.
        mapped = peak_kib()
        try:
            for line in Path("/proc/self/status").read_text().splitlines():
                if line.startswith("VmSize:"):
                    mapped = int(line.split()[1])
        except OSError:
            pass
        if mapped*1024 >= allowed:
            raise MemoryError("insufficient address space for the synthesizer")
        resource.setrlimit(resource.RLIMIT_AS, (allowed, original[1]))
    try:
        if seconds is not None:
            handler = signal.signal(signal.SIGALRM, expired)
            signal.setitimer(signal.ITIMER_REAL, seconds)
        yield
    finally:
        if seconds is not None:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, handler)
        if memory_mib is not None:
            resource.setrlimit(resource.RLIMIT_AS, original)


def score(report):
    if report["domain"]["kind"] == "priority":
        # A guard proves an upper bound of one, even when it improves every
        # active row. Compare policies on the same recorded inputs at equal q.
        return (Fraction(report["fitted"]),
                max(Fraction(v["chosen"]) for v in report["comparison"].values()), report["nodes"])
    if report["domain"]["kind"] in ("template", "symbolic"):
        return (Fraction(report["maximum"]), report["inspections"], report["nodes"])
    return (Fraction(report["maximum"]), report["nodes"])


def keep_best(out, data, tree, report):
    proof = out/"proof.jsonl"
    complete = report["status"] in ("conditional", "verified")
    previous, incumbent = None, None
    if proof.exists():
        previous = proof.read_bytes()
        if previous == data:
            incumbent = report
        else:
            try:
                incumbent = check(previous, report["profile"])
            except ValueError as exc:
                report["previous_error"] = str(exc)
    same = incumbent and incumbent["config_sha256"] == report["config_sha256"]
    # A checkpoint can have the same policy and price as a full run, yet
    # contain fewer comparison witnesses. Do not lose the previous audit.
    accept = complete
    if complete and same and incumbent["status"] != "incomplete":
        new, old = score(report), score(incumbent)
        accept = new < old or (new == old and report["optimization"] != "interrupted")
    if accept:
        publish(proof, data)
        save(out/"tree.json", tree)
        previous, incumbent = data, report
    if incumbent and incumbent["status"] != "incomplete":
        report["incumbent_sha256"] = hashlib.sha256(previous).hexdigest()
        report["incumbent"] = {k: incumbent[k] for k in (
            "config_sha256", "tree_sha256", "status", "scope", "q", "fitted", "maximum", "nodes")
            if k in incumbent}
        report["incumbent"]["same_experiment"] = report["config_sha256"] == incumbent["config_sha256"]


def publish_trials(folder, out, report):
    """Keep the audit of a finished Priority search across interrupted retries."""
    completed = (report.get("incumbent_sha256") == report["candidate_sha256"]
                 and report["optimization"] in ("bounded-alternation", "fixed-system"))
    destination = out if completed else out/"candidate-trials"
    artifacts = {}
    for path in sorted(folder.iterdir()):
        destination.mkdir(exist_ok=True)
        target = destination/path.name
        artifacts[str(target.relative_to(out))] = hashlib.sha256(path.read_bytes()).hexdigest()
        path.replace(target)
    if artifacts:
        report["trial_files"] = artifacts
        save(destination/"trial-manifest.json", dict(
            candidate_sha256=report["candidate_sha256"], complete=completed, files=artifacts))


def hide(cfg, tree, paths):
    """Keep the supplied classifier except for named subtrees or selected actions."""
    kind = cfg["domain"]["kind"]
    require(kind in ("finite", "symbolic"), "holes require a decision tree")
    fixed = tree["tree"] if kind == "finite" else tree
    if cfg["domain"].get("components"):
        require(tree["kind"] == "components" and all(p.startswith("/next/") for p in paths),
                "component holes must start with /next/")
        fixed, paths = tree["next"], [p[5:] for p in paths]
    for path in paths:
        require(path.startswith("/"), "hole must be a path such as /no/yes/next")
        node = fixed
        for key in path[1:].split("/"):
            require(key in ("yes", "no", "next") and key in node, "hole outside supplied tree")
            node = node[key]
        require(node["kind"] not in ("impossible", "hole", "local-hole"), "invalid hole")
        local = node["kind"] in ("assign-both", "local", "products", "pair-fold", "observe")
        node.clear()
        node["kind"] = "local-hole" if local else "hole"
    return normalize(dict(cfg, fixed=fixed))


def run(cfg, out, resume=False, *, seconds=None, memory_mib=None, imported=None, states=None,
        incidences=DEFAULT_INCIDENCES, refit_from=None):
    refit = None
    if refit_from is not None:
        from .synthesis.triples import propose
        require(cfg["measure"] == TRIPLES and imported is None and "fixed" not in cfg,
                "refit requires an unfrozen degree-three experiment")
        require(refit_from.resolve().parent != out.resolve(), "use a new directory for the fitted experiment")
        started = time.monotonic()
        data = refit_from.read_bytes()
        seed = check(data, cfg["profile"])
        require(seed["config_sha256"] == digest(cfg) and seed["status"] == "verified" and seed["full_synthesis"],
                "refit requires a verified root for the supplied experiment")
        refit = propose(seed)
        refit.update(source_proof=hashlib.sha256(data).hexdigest(),
                     seconds=time.monotonic()-started, verification_seconds=seed["seconds"])
        cfg = normalize(dict(cfg, target=refit["target"], domain=dict(cfg["domain"], discount=refit["discount"])))
    if imported is not None:
        require(not resume and "fixed" not in cfg, "import requires a complete unfrozen tree")
        cfg = normalize(dict(cfg, imported=digest(imported)))
    else:
        require("imported" not in cfg, "supply the imported tree with --import-tree")
    out.mkdir(parents=True, exist_ok=True)
    kind = cfg["domain"]["kind"]
    lemmas = registry(kind)
    contract = language(cfg)
    key = digest(dict(config=cfg, language=contract, registry=lemmas))
    if refit:
        key = digest([key, refit["source_proof"]])
    completed = []
    if resume:
        checkpoint = read_json((out/"queue.json").read_text())
        require(key == checkpoint["experiment"], "cannot resume a different experiment")
        completed = checkpoint["completed"]
    budget = Budget(cfg, completed, compact_history=True)
    require(incidences >= 0, "invalid incidence budget")
    budget.incidence_limit = incidences
    if states is not None:
        require(states >= 0, "invalid state budget")
        budget.limit = states
    resources = dict(seconds=seconds, memory_mib=memory_mib, states=budget.limit, incidences=incidences)
    save(out/"config.json", cfg)
    manifest = dict(experiment=key, config_sha256=digest(cfg), language=contract,
                    language_sha256=digest(contract), registry=lemmas, registry_sha256=digest(lemmas),
                    provenance=provenance(cfg, refit=refit), seed=cfg["seed"], limits=cfg["limits"], resources=resources)
    # Hashing the Priority control and regression files must not read them
    # before the independent contact-order search.
    if kind != "priority":
        manifest["sources"] = source_hashes(kind)
    save(out/"manifest.json", manifest)
    # The generator cannot overwrite the published trial catalogue until
    # the candidate has passed verification and incumbent selection.
    stage = tempfile.TemporaryDirectory(dir=out) if kind == "priority" else nullcontext(out)
    with stage as folder:
        budget.out = Path(folder)
        return attempt(budget, out, manifest, imported, refit)


def attempt(budget, out, manifest, imported, refit):
    cfg = budget.config
    kind = cfg["domain"]["kind"]
    resources = manifest["resources"]
    start = time.monotonic()
    if imported is not None:
        budget.optimization = "manual-import"
        budget.record(kind="import", sha256=cfg["imported"])
        plan = Plan(None, 0, imported)
    else:
        try:
            with limits(resources["seconds"], resources["memory_mib"]):
                if budget.limit == 0 and not budget.initial and "fixed" not in cfg:
                    budget.defer(kind, reason="state-limit")
                    plan = unresolved("state-limit")
                else:
                    plan = search(budget)
        except (SearchTimeout, MemoryError) as exc:
            reason = "timeout" if isinstance(exc, SearchTimeout) else "memory-limit"
            budget.defer(kind, reason=reason, resume="replay admitted states and continue")
            budget.record(kind="interrupted", reason=reason, **budget.stats)
            plan = budget.checkpoint or unresolved(reason, states=len(budget.visited))
            if budget.checkpoint and kind in ("template", "symbolic"):
                with Worker() as worker:
                    plan = with_components(cfg, LocalSearch(budget, worker).materialize(plan))
            budget.optimization = "interrupted"
    elapsed = time.monotonic()-start
    if kind == "priority":
        save(out/"manifest.json", dict(manifest, sources=source_hashes(kind)))
    stats = dict(**budget.stats, seconds=elapsed, peak_kib=peak_kib(),
                 children_peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    with writer(out/"history.jsonl") as stream:
        for record in budget.history:
            stream.write(record+"\n")
    budget.history.clear()
    save(out/"queue.json", dict(experiment=manifest["experiment"], completed=sorted(budget.visited) if budget.pending else [],
                               pending=list(budget.pending.values()), limits=cfg["limits"],
                               state_budget=budget.limit, incidence_budget=budget.incidence_limit))
    data = certificate(cfg, plan.node)
    publish(out/"candidate.jsonl", data)
    report = check(data, cfg["profile"])
    if imported is None:
        require(report["maximum"] == plan.summary()["cost"], "generator and verifier disagree on mass")
        require(report["nodes"] == plan.size, "generator and verifier disagree on proof size")
    publish(out/"open.jsonl", "".join(encode(r)+"\n" for r in report["obligations"]))
    report["verification"] = dict(seconds=report.pop("seconds"), peak_kib=report.pop("peak_kib"))
    report["synthesis"] = stats
    report["provenance"] = provenance(cfg, plan.node, refit)
    report["optimization"] = getattr(budget, "optimization", "bounded" if not budget.pending else "interrupted")
    report["candidate_sha256"] = hashlib.sha256(data).hexdigest()
    keep_best(out, data, plan.node, report)
    if kind == "priority":
        publish_trials(budget.out, out, report)
    if report["open"] or (out/"violation-trace.json").is_file():
        from .synthesis.failures import save_violation
        start = time.monotonic()
        save_violation(out, cfg, plan.node, report)
        report["diagnostics_seconds"] = time.monotonic()-start
    save(out/"report.json", report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--resume", action="store_true", help="extend a deterministic state budget")
    parser.add_argument("--states", type=int, help="override admissions for this invocation")
    parser.add_argument("--incidences", type=int, default=DEFAULT_INCIDENCES,
                        help="maximum stored finite structures for local observations")
    parser.add_argument("--seconds", type=float, help="limit synthesis wall time, excluding replay")
    parser.add_argument("--memory-mib", type=int, help="limit synthesis process address space")
    parser.add_argument("--import-tree", type=Path, help="verify a complete tree and label it derived")
    parser.add_argument("--refit-from", type=Path, help="fit q and the triple discount, then synthesize a fresh tree")
    parser.add_argument("--hole", action="append", help="resynthesize a path inside --import-tree")
    args = parser.parse_args()
    try:
        config = normalize(read_json(args.config.read_text()))
        tree = read_json(args.import_tree.read_text()) if args.import_tree else None
        if args.import_tree:
            require(type(tree) is dict, "expected a complete tree object")
        if args.hole:
            require(tree is not None, "--hole requires --import-tree")
            config, tree = hide(config, tree, args.hole), None
        report = run(config, args.out, args.resume, seconds=args.seconds, memory_mib=args.memory_mib,
                     imported=tree, states=args.states, incidences=args.incidences, refit_from=args.refit_from)
    except (ValueError, KeyError, TypeError, OSError, RuntimeError) as e:
        parser.error(str(e))
    print(json.dumps({k: report[k] for k in ("status", "scope", "origin", "q", "fitted", "open", "maximum",
                                            "optimization", "synthesis", "incumbent") if k in report}))
    return int(report["status"] == "incomplete")


if __name__ == "__main__":
    sys.exit(main())
