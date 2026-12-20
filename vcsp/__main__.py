"""Generate, use and independently replay Boolean VCSP rules and policies."""

import argparse
import json
import sys
import time
from pathlib import Path

from synthesis.io import peak_kib, save
from verifier.vcsp.dispatch import verify

from . import tasks
from .core import PROFILES, Formula, encoded, load_instance, loads, read, require


def output(obj):
    print(json.dumps(obj, ensure_ascii=False, sort_keys=True, allow_nan=False))


def parser():
    cli = argparse.ArgumentParser(prog="python3 -m vcsp", description=__doc__)
    apps = cli.add_subparsers(dest="cmd", required=True)

    def generator(name, help):
        sub = apps.add_parser(name, help=help)
        sub.add_argument("--out", type=Path, required=True)
        return sub

    generator("catalog", "synthesize the full weighted pair catalog")
    generator("interfaces", "synthesize a cost representation on two opaque tail inputs")
    sub = generator("frontier", "derive admissible existential tests from projection outputs")
    sub.add_argument("--roles", type=int, default=8, help="maximum number of internal names")
    sub.add_argument("--slots", type=int, default=8, help="maximum size of a block")
    sub.add_argument(
        "--rates",
        nargs=2,
        type=int,
        choices=(1, 2),
        default=(2, 2),
        metavar=("NAMES", "UNITS"),
        help="loss budgets per removed slot",
    )

    def region(sub):
        sub.add_argument("--roles", nargs=2, type=int, required=True, metavar=("MIN", "MAX"))
        sub.add_argument("--slots", nargs=2, type=int, required=True, metavar=("MIN", "MAX"))
        sub.add_argument("--ports", type=int)
        sub.add_argument("--dirty", type=int)

    sub = generator("boundary", "derive joint boundary counts implied by failed window tests")
    sub.add_argument("windows", type=Path, help="a frontier certificate or a JSON list of negative tests")
    sub.add_argument("--profile", choices=PROFILES, help="profile of the optional sample")
    sub.add_argument("--instance", type=Path, help="also check all the premises on this input")
    region(sub)
    sub = generator("window", "check a neighbourhood query and try to replace its first match")
    sub.add_argument("profile", choices=PROFILES)
    sub.add_argument("instance", type=Path)
    region(sub)
    sub.add_argument("--point", default='{"m":2}')
    sub = generator("transfer", "run all six directed pair transfers")
    sub.add_argument("--catalog", type=Path)
    sub = generator("transport", "derive an incidence bound for repeated local rewrites")
    sub.add_argument("library", type=Path)
    sub.add_argument("--mode", choices=("literal", "variable"), default="variable")
    sub.add_argument("--degree", type=int, default=3)
    sub.add_argument("--pair-limit", type=int)
    sub.add_argument("--instance", type=Path, help="also check the parent premises on this input")
    sub = generator("impact", "bound changes to structural counters under every library edit")
    sub.add_argument("library", type=Path)
    sub.add_argument("--point", required=True, help="price of m and counted left sides as JSON")
    sub = generator("local", "search a local cover and save a reusable library")
    sub.add_argument("config", type=Path)
    sub.add_argument("--max-pins", type=int)
    sub = generator("refute", "exhibit a concrete instance on which a conjecture changes the optimum")
    sub.add_argument("source", type=Path, help="a bare transition or saved draft library")
    sub.add_argument("--id", help="draft ID if the library contains several")
    sub = generator("tune", "jointly choose a cover, output patterns to count and their prices")
    sub.add_argument("config", type=Path)
    sub.add_argument("--features", type=int, choices=(0, 1, 2), default=2)
    sub.add_argument("--grid", type=int, default=8)
    sub.add_argument("--depth", type=int, default=0, help="try up to this many open rewrites in each arm")
    sub.add_argument(
        "--limit", type=int, default=500, help="maximum number of edits examined per initial arm"
    )
    sub.add_argument("--cap", type=int, default=4, help="counter cap for Min-Ones")
    sub = generator("mine", "learn reusable open rules from verified concrete executions")
    sub.add_argument("source", type=Path, help="attainment, composition or patches certificate")
    sub.add_argument("--q", help="scalar price for m or Min-Ones k, otherwise read from source")
    sub.add_argument("--depth", type=int, default=2)
    sub.add_argument("--limit", type=int, default=2000, help="number of edits per initial arm")
    sub = generator("discover", "generalize incident slots and synthesize equivalent smaller gates")
    sub.add_argument("profile", choices=PROFILES)
    sub.add_argument("instance", type=Path)
    sub.add_argument("--private", action="append", type=int, default=[], help="close this name")
    sub.add_argument("--port", dest="ports", action="append", type=int, default=[])
    sub.add_argument("--fixed", action="store_true", help="specialize to these input weights")
    sub.add_argument("--depth", type=int, default=2)
    sub.add_argument("--limit", type=int, default=500)
    sub.add_argument("--slots", type=int, default=6)
    sub = generator("rules", "derive guarded actions for a Boolean task")
    sub.add_argument("task", type=Path)
    sub = generator("transfer-rules", "check a rule library against a new task")
    sub.add_argument("source", type=Path)
    sub.add_argument("task", type=Path)
    sub = generator("chain", "check conversions and lift a terminal optimum")
    sub.add_argument("task", type=Path)
    sub.add_argument("instance", type=Path)
    sub.add_argument(
        "--step",
        action="append",
        nargs=3,
        default=[],
        metavar=("TASK", "INSTANCE", "PORTS"),
        help="next declaration, instance, comma-separated port numbers or -",
    )
    sub.add_argument(
        "--project",
        action="append",
        default=[],
        metavar="PORTS",
        help="after manual steps, synthesize a table on these ports (comma-separated or -)",
    )
    sub = generator("compare", "compare two fixed cost tables on a common boundary")
    sub.add_argument("task", type=Path)
    sub.add_argument("left", type=Path)
    sub.add_argument("right", type=Path)
    sub.add_argument("--right-task", type=Path)
    sub.add_argument("--ports", type=int, nargs="*", required=True)
    sub = apps.add_parser("task", help="validate a task and optionally evaluate one assignment")
    sub.add_argument("task", type=Path)
    sub.add_argument("--instance", type=Path)
    sub.add_argument("--true", type=int, nargs="*", help="indices set to one (default all zero)")
    sub = generator("policy", "synthesize a global strategy")
    sub.add_argument("profile", help="profile name or path to a boolean-task-1 file")
    sub.add_argument(
        "--strategy",
        choices=["auto", "cut", "dominance", "support", "eliminate", "enumerate"],
        help="use generic table synthesis even for a recognized task",
    )
    sub.add_argument("--reuse", type=Path, help="check and attach an existing policy to a task")
    sub.add_argument(
        "--prices",
        type=Path,
        help="use explicit four-coordinate Weighted prices from JSON instead of numerical optimization",
    )
    sub.add_argument(
        "--features",
        type=int,
        choices=[1, 2, 3, 4],
        help="m, add degree3, unit, degree4 and a binary observation",
    )
    sub.add_argument("--no-neighbour", action="store_true")
    sub.add_argument(
        "--horizon",
        type=int,
        choices=(8, 9, 10),
        help="largest slot decrease enumerated explicitly in four-coordinate Weighted",
    )
    sub.add_argument("--minority-only", action="store_true", help="restrict the terminal to minority units")
    sub.add_argument(
        "--windows", type=Path, help="a frontier certificate or a JSON list of weighted boundary tests"
    )
    sub.add_argument("--single-clause", action="store_true", help="Min-Ones control using one clause")
    sub.add_argument(
        "--depth",
        type=int,
        choices=range(7),
        help="Min-Ones conflict depth, 0 for one violation, default also tries unbounded composition",
    )
    sub.add_argument(
        "--ratio",
        metavar="R",
        help="Signed scope min(AND) >= R * max(OR), integer or rational, default unrestricted",
    )
    sub.add_argument(
        "--simple", action="store_true", help="Signed subset control without a weighted subproblem"
    )
    sub.add_argument("--residual", type=Path, help="reuse a weighted policy in Signed for R > 1")
    sub = apps.add_parser("verify", help="replay an artifact")
    sub.add_argument("certificate", type=Path)
    sub = apps.add_parser("explain", help="verify and print local rules, guards and prices in Russian")
    sub.add_argument("certificate", type=Path)
    sub.add_argument("--id", help="select one library entry")
    sub = generator("lower", "bound reweighting of a fixed weighted effect system")
    sub.add_argument("policy", type=Path)
    sub.add_argument(
        "--minimize",
        action="store_true",
        help="try deleting slots, deleting literals and resetting weights to one",
    )
    sub.add_argument(
        "--witness",
        type=Path,
        action="append",
        default=[],
        help="also require real executions attaining all active cuts, repeat for each WCNF",
    )
    sub = apps.add_parser("solve", help="solve with a policy or directly from a Boolean task")
    sub.add_argument("policy", type=Path)
    sub.add_argument("instance", type=Path)
    sub.add_argument("--k", type=int)
    sub.add_argument("--library", type=Path, action="append", default=[])
    sub.add_argument(
        "--prefix", type=Path, help="execute a verified composition, window or unpinned reduction first"
    )
    sub.add_argument("--audit", action="store_true")
    sub.add_argument("--report", type=Path)
    sub = apps.add_parser("interactive", help="make, save and reuse open configurations")
    sub.add_argument("--script", type=Path)
    for name in ("reduce", "rewrite", "compose", "convert"):
        sub = generator(
            name,
            {
                "reduce": "find a sequence of equivalent projections",
                "rewrite": "learn reusable identities on demand and apply them iteratively",
                "compose": "search combinations of saved transitions",
                "convert": "translate native input to a cost function",
            }[name],
        )
        sub.add_argument("profile", choices=PROFILES)
        sub.add_argument("instance", type=Path)
        if name != "convert":
            sub.add_argument("--depth", type=int, default=1 if name == "reduce" else 2)
            sub.add_argument(
                "--point",
                default='{"m":2}' if name == "reduce" else None,
                help="JSON map of features to exact bases (default from impact certificate, else m=2)",
            )
        if name == "compose":
            sub.add_argument("--library", type=Path, required=True)
            sub.add_argument("--limit", type=int, default=500)
            sub.add_argument("--force", action="store_true")
        if name == "rewrite":
            sub.add_argument("--library", type=Path)
            sub.add_argument("--export", type=Path, help="save the resulting reusable identities")
            sub.add_argument("--no-learn", dest="learn", action="store_false")
            sub.add_argument("--fixed", action="store_true")
            sub.add_argument("--slots", type=int, default=4)
            sub.add_argument("--rounds", type=int, default=32)
            sub.add_argument("--limit", type=int, default=500)
        if name == "reduce":
            sub.add_argument("--pin", type=int, action="append", default=[])
            sub.add_argument(
                "--probe",
                action="append",
                type=loads,
                help='request incidence accounting, e.g. ["literal",1,2]',
            )
            sub.add_argument("--semantic-only", action="store_true")
            sub.add_argument("--tables", type=int, default=0, help="allow dense outputs of this arity")
            sub.add_argument("--private", type=int, default=2)
            sub.add_argument("--slots", type=int, default=5)
            sub.add_argument("--beam", type=int, default=4)
    sub = generator("experiment", "run controlled synthesis comparisons in a directory")
    sub.add_argument("--long", action="store_true")
    return cli


def window_tests(path):
    tests = read(path)
    if type(tests) is dict:
        require(tests["format"] in ("vcsp-window-family-1", "vcsp-boundary-1"), "expected window tests")
        verify(tests)
        tests = tests["tests"]
    return tests


def build_policy(args):
    if args.profile in PROFILES:
        require(args.reuse is None and not args.strategy, "--reuse and --strategy require a task file")
        return profile_policy(args)
    task = read(args.profile)
    args.profile = tasks.backend(task) if args.strategy in (None, "enumerate") else None
    if args.reuse or args.strategy or args.profile == tasks.REFERENCE:
        require(not (args.reuse and args.strategy), "choose reuse or synthesis")
        require(
            not (
                args.simple
                or args.residual
                or args.horizon
                or args.minority_only
                or args.prices
                or args.features
                or args.no_neighbour
                or args.windows
                or args.single_clause
            )
            and args.depth is None
            and args.ratio is None,
            "profile options are unavailable for reuse or table strategies",
        )
        if args.reuse:
            return tasks.envelope(task, read(args.reuse))
        if args.strategy == "enumerate":
            require(args.profile == tasks.REFERENCE, "enumeration wrapper requires an unrecognized task")
            return tasks.envelope(task, None)
        from .task_synthesis import synthesize

        return synthesize(task, args.strategy or "auto")
    if args.ratio is None:
        args.ratio = task.get("ratio")
    return tasks.envelope(task, profile_policy(args))


def profile_policy(args):
    require(
        args.profile == "signed" or not (args.simple or args.residual),
        "--simple and --residual are for Signed",
    )
    require(not args.single_clause or args.profile == "minones", "--single-clause is for Min-Ones")
    require(
        not (args.horizon or args.minority_only or args.prices)
        or (args.profile == "weighted" and args.features in (None, 4)),
        "horizon, minority-only and prices require four-coordinate Weighted",
    )
    require(
        args.depth is None or (args.profile == "minones" and not args.single_clause),
        "--depth requires a Min-Ones conflict policy",
    )
    if args.profile == "weighted":
        from .policy import weighted

        require(args.ratio is None, "--ratio is for Signed only")
        from .packing import WINDOWS

        point = None
        if args.prices:
            from .attain import AXES
            from .core import fields, rational

            prices = read(args.prices)
            fields(prices, *AXES)
            point = [rational(prices[k]) for k in AXES]
            require(1 < point[0] <= 2 and all(0 < x <= 1 for x in point[1:]), "invalid prices")
        windows = WINDOWS
        if args.windows:
            from verifier.vcsp.interfaces import conditions

            from .interfaces import synthesize

            require(args.features in (None, 4), "window observations need four features")
            tests = window_tests(args.windows)
            windows = conditions({"tests": tests, "table": synthesize()})
        doc = weighted(
            args.features or 4,
            point=point,
            pins_allowed=not args.no_neighbour,
            windows=windows,
            horizon=args.horizon or 9,
            minority_only=args.minority_only,
        )
    else:
        from .other import minones_policy, signed_policy

        require(
            not args.features and not args.no_neighbour and not args.windows,
            "weighted option on another profile",
        )
        if args.profile == "minones":
            require(args.ratio is None, "--ratio is for Signed only")
            doc = minones_policy(single=args.single_clause, depth=args.depth)
        else:
            doc = signed_policy(
                args.ratio or 0,
                simple=args.simple,
                residual=read(args.residual) if args.residual else None,
            )
    return doc


def solve(args, started):
    """Keep task chains, generic strategies and profile execution separate."""
    policy = read(args.policy)
    prefix = read(args.prefix) if args.prefix else None
    trace = [] if args.report else None
    task = None
    if policy["format"] == "boolean-task-1":
        from .task_synthesis import synthesize

        policy = synthesize(policy)
    if policy["format"] == tasks.POLICY:
        from verifier.vcsp.task import binding

        executor = binding(policy)
        task = policy["task"]
        if prefix is not None and prefix.get("format") == "vcsp-task-chain-1":
            from verifier.vcsp.task_rules import same

            from .core import integer, price

            require(not args.library, "a fixed chain does not use a library")
            require(verify(policy)["status"] == "verified", "incomplete policy")
            same(prefix["states"][0]["instance"], read(args.instance), "wrong initial instance")
            checked = verify(prefix, task=task)
            answer = checked["answer"]
            if args.k is not None and price(prefix["cost"]) > integer(args.k):
                answer = None
            if args.report:
                save(args.report, {"answer": answer, "verification": checked})
            return answer
        if executor == "tables":
            from .table_solver import TableSolver

            require(prefix is None, "expected a task chain")
            solver = TableSolver(
                policy, libraries=[read(p) for p in args.library], audit=args.audit, trace=trace
            )
            ready = time.monotonic()
            answer = solver.solve(args.instance, args.k)
            if args.report:
                save(
                    args.report,
                    {
                        "answer": answer,
                        "verification": solver.report,
                        "trace": trace,
                        "stats": solver.stats,
                        "load_seconds": ready - started,
                        "solve_seconds": time.monotonic() - ready,
                        "peak_kib": peak_kib(),
                    },
                )
            return answer
        f = tasks.load(task, args.instance)
        if policy["policy"] is None:
            require(not args.library and prefix is None, "reference enumeration has no rewrite library")
            answer = tasks.baseline(f, args.k)
            if args.report:
                save(
                    args.report,
                    {
                        "answer": answer,
                        "verification": verify(policy),
                        "stats": {"assignments": 2 ** len(f.variables)},
                    },
                )
            return answer
        policy = policy["policy"]
    else:
        f = load_instance(policy["profile"], args.instance)

    from .runtime import Solver

    solver = Solver(policy, library=[read(p) for p in args.library], audit=args.audit, trace=trace)
    ready = time.monotonic()
    answer = solver.solve(f, args.k, prefix=prefix)
    if task and args.audit and answer is not None:
        original = tasks.load(task, args.instance, explicit=True)
        selected = set(answer["true"])
        require(original.value(selected) == f.value(selected), "task adapter changed objective")
    if args.report:
        report = dict(solver.report)
        if task:
            report.update(task=task["name"], backend=policy["profile"])
        save(
            args.report,
            {
                "answer": answer,
                "stats": solver.stats,
                "verification": report,
                "prefix": {"scope": "one-instance", "format": prefix["format"], "status": "verified"}
                if prefix is not None
                else None,
                "load_seconds": ready - started,
                "solve_seconds": time.monotonic() - ready,
                "peak_kib": peak_kib(),
                "trace": trace,
            },
        )
    return answer


def main(args):
    started = time.monotonic()
    report = {}
    cmd = args.cmd
    if cmd == "interactive":
        from .session import COMMANDS, Session

        shell = Session()
        if not args.script and sys.stdin.isatty():
            print(COMMANDS)
        source = args.script.read_text().splitlines() if args.script else sys.stdin
        for line in source:
            if line.strip() == "quit":
                break
            try:
                reply = shell.execute(line)
            except (ValueError, OSError, KeyError, AttributeError, TypeError, IndexError) as exc:
                if args.script or not sys.stdin.isatty():
                    raise
                reply = {"error": str(exc)}
            if reply is not None:
                output(reply)
        return 0
    if cmd == "task":
        task = read(args.task)
        result = {"task": task["name"], "backend": tasks.backend(task)}
        if result["backend"] == tasks.REFERENCE:
            from .task_synthesis import synthesize

            result["backend"] = synthesize(task)["policy"]["method"]
        if args.instance:
            f = tasks.load(task, args.instance, explicit=True)
            ones = set(args.true or ())
            require(ones <= f.variables, "assignment refers to absent variables")
            result.update(true=sorted(ones), cost=encoded(f.value(ones)))
        else:
            require(args.true is None, "--true requires an instance")
        output(result)
        return 0
    inputs = []
    if cmd == "chain":
        for task_path, instance_path, _ in args.step:
            inputs.extend([Path(task_path), Path(instance_path)])
    if cmd == "policy" and args.profile not in PROFILES:
        inputs.append(Path(args.profile))
    for key in (
        "config",
        "reuse",
        "task",
        "left",
        "right",
        "right_task",
        "source",
        "catalog",
        "policy",
        "instance",
        "library",
        "windows",
        "prefix",
        "residual",
        "prices",
        "witness",
    ):
        value = getattr(args, key, None)
        if value:
            inputs.extend(value if type(value) is list else [value])
    for key in ("out", "report", "export"):
        path = getattr(args, key, None)
        if path:
            require(all(path.resolve() != item.resolve() for item in inputs), "output overlaps input")
            inputs.append(path)
    if cmd == "solve":
        output(solve(args, started))
        return 0
    if cmd == "explain":
        from .explain import explain

        print(explain(read(args.certificate), args.id))
        return 0
    if cmd == "verify":
        check = verify(read(args.certificate))
        output(check)
        return int(check["status"] != "verified")
    if cmd == "experiment":
        from .experiments import run

        output(run(args.out, args.long))
        return 0
    if cmd == "lower":
        from .optimize import lower

        require(not args.minimize or args.witness, "--minimize requires --witness")
        policy = read(args.policy)
        verify(policy, "weighted")
        doc = lower(policy)
        if args.witness:
            from .attain import certificate

            doc = certificate(
                doc,
                [load_instance("weighted", f) for f in args.witness],
                minimize=args.minimize,
                report=report,
            )
    elif cmd == "rules":
        from .task_synthesis import library

        doc = library(read(args.task))
    elif cmd == "transfer-rules":
        from .task_synthesis import transfer

        doc = transfer(read(args.source), read(args.task))
    elif cmd == "chain":
        from .task_chain import chain, projection

        states = [{"task": read(args.task), "instance": read(args.instance)}]
        boundaries = []
        for task_path, instance_path, ports in args.step:
            states.append({"task": read(task_path), "instance": read(instance_path)})
            boundaries.append([] if ports == "-" else list(map(int, ports.split(","))))
        for ports in args.project:
            boundaries.append([] if ports == "-" else list(map(int, ports.split(","))))
            states.append(projection(states[-1], boundaries[-1]))
        doc = chain(states, boundaries)
    elif cmd == "compare":
        from verifier.vcsp.comparison import FORMAT, compare

        task = read(args.task)
        left = {"task": task, "instance": read(args.left)}
        right = {"task": read(args.right_task) if args.right_task else task, "instance": read(args.right)}
        doc = {
            "format": FORMAT,
            "left": left,
            "right": right,
            "ports": args.ports,
            "result": compare(left, right, args.ports),
        }
    elif cmd == "catalog":
        from .pairs import catalog

        doc = catalog()
    elif cmd == "interfaces":
        from .interfaces import synthesize

        doc = synthesize()
    elif cmd == "frontier":
        from .frontier import frontier

        doc = frontier(args.roles, args.slots, args.rates)
        report = {"bounds": doc["bounds"], "tests": doc["tests"]}
    elif cmd == "boundary":
        from .boundary import certificate
        from .windows import window

        require(bool(args.profile) == bool(args.instance), "supply both --profile and --instance")
        block = window(args.roles, args.slots, args.ports, args.dirty)
        sample = load_instance(args.profile, args.instance) if args.instance else None
        doc = certificate(window_tests(args.windows), block, sample)
    elif cmd == "transfer":
        from .pairs import catalog
        from .transfer import summary, transfer

        source = read(args.catalog) if args.catalog else catalog()
        verify(source)
        doc = transfer(source)
        report = summary(doc["cases"])
    elif cmd == "transport":
        from .library import unpack
        from .transport import certificate

        entries = unpack(read(args.library))
        require(all("rule" in item for item in entries), "transport needs fixed local identities")
        rules = [item["rule"] for item in entries]
        profile = rules[0]["pattern"]["profile"]
        sample = load_instance(profile, args.instance) if args.instance else None
        doc = certificate(
            rules, mode=args.mode, degree=args.degree, pair_limit=args.pair_limit, sample=sample
        )
    elif cmd == "impact":
        from .impact import certificate

        doc = certificate(read(args.library), loads(args.point))
    elif cmd == "tune":
        from .tune import tune

        doc, report = tune(
            read(args.config),
            maximum=args.features,
            grid=args.grid,
            cap=args.cap,
            depth=args.depth,
            limit=args.limit,
        )
    elif cmd == "mine":
        from .mine import mine

        doc, report = mine(read(args.source), q=args.q, depth=args.depth, limit=args.limit)
    elif cmd == "refute":
        from .refute import proposal, refute

        doc, report = refute(*proposal(read(args.source), args.id))
    elif cmd == "local":
        from .library import bundle, entry
        from .session import run_local

        cfg = read(args.config)
        if args.max_pins is not None:
            cfg["grammar"]["max_pins"] = args.max_pins
        report = run_local(cfg)
        if "rule" in report:
            doc = bundle(
                [entry(args.config.stem, report.pop("rule"), cfg["grammar"]["outside"], origin="synthesized")]
            )
        else:
            doc = bundle([], [{"id": args.config.stem, "config": cfg, "reason": report["open"]}])
    elif cmd == "policy":
        doc = build_policy(args)
    else:
        f = load_instance(args.profile, args.instance)
        if cmd in ("compose", "rewrite"):
            source = read(args.library) if args.library else None
            point = (
                loads(args.point)
                if args.point is not None
                else (source["point"] if source and source.get("format") == "vcsp-impact-1" else {"m": 2})
            )
        if cmd == "convert":
            doc = f.data()
            require(Formula.parse(doc) == f, "serialization changed objective")
            save(args.out, doc)
            output({"profile": f.profile, "factors": len(f.factors), "path": str(args.out)})
            return 0
        if cmd == "window":
            from .windows import certificate, window

            doc = certificate(f, window(args.roles, args.slots, args.ports, args.dirty), loads(args.point))
            report = {"query": doc["query"], "witness": doc["witness"]}
        elif cmd == "discover":
            from .discover import discover

            doc, report = discover(
                f,
                private=args.private,
                ports=args.ports,
                fixed=args.fixed,
                slots=args.slots,
                depth=args.depth,
                limit=args.limit,
            )
        elif cmd == "rewrite":
            from .rewrite import rewrite

            doc, report = rewrite(
                f,
                point,
                library=source,
                learn=args.learn,
                slots=args.slots,
                depth=args.depth,
                limit=args.limit,
                rounds=args.rounds,
                fixed=args.fixed,
            )
        elif cmd == "reduce":
            from .facts import certificate

            require(not (args.probe and args.semantic_only), "cannot both request and skip accounting")
            doc, report = certificate(
                f,
                args.pin,
                loads(args.point),
                [] if args.semantic_only else args.probe,
                depth=args.depth,
                slots=args.slots,
                tables=args.tables,
                private=args.private,
                beam=args.beam,
            )
        elif cmd == "compose":
            from .library import compose

            doc, report = compose(f, source, point, depth=args.depth, limit=args.limit, force=args.force)
    built = time.monotonic()
    checked = verify(doc)
    save(args.out, doc)
    if cmd == "rewrite" and args.export:
        save(args.export, doc.get("library", doc))
    output(
        {
            "report": report,
            "verification": checked,
            "path": str(args.out),
            "build_seconds": built - started,
            "replay_seconds": time.monotonic() - built,
            "peak_kib": peak_kib(),
        }
    )
    return int(checked["status"] != "verified")


if __name__ == "__main__":
    try:
        sys.exit(main(parser().parse_args()))
    except (ValueError, KeyError, AttributeError, IndexError, OSError, ArithmeticError, TypeError) as exc:
        print(f"vcsp: {exc}", file=sys.stderr)
        sys.exit(1)
