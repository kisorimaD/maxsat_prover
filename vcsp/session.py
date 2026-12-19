"""Line-oriented lab. The same operations work in a file and an interactive shell."""

from copy import deepcopy
from pathlib import Path
from shlex import split

from synthesis.io import save
from verifier.vcsp.library import library
from verifier.vcsp.local import analyze, verify

from .core import PROFILES, fields, integer, read, require
from .library import bundle, entry, projection, unpack
from .local import reprice, synthesize
from .pairs import synthesize as fold
from .pattern import RULE, action, exposed, grouped, names, validate


def run_local(config, fixed=()):
    fields(config, "pattern", "grammar", "q", "mark")
    result = synthesize(**config, fixed=fixed)
    if "rule" in result:
        result["verification"] = verify(result["rule"])
    return result


def translate(rule, target):
    """Transport a rule without assuming the target has the same symmetries."""
    require(target in PROFILES, "unknown profile")
    out = deepcopy(rule)
    p = out["pattern"]
    p.update(
        profile=target, weights="hard" if target == "minones" else "layer" if p["weights"] == "layer" else "*"
    )
    validate(p)
    return out, analyze(p, out["actions"])


def local_fold(pattern):
    inner = pattern["private"]
    require(len(inner) == 2 and not names(pattern) - set(inner), "expected two private variables only")
    heads = []
    for op, args, _ in pattern["rows"]:
        require(op == "or" and args, "expected OR heads")
        heads.append("".join("+" if v in args else "-" if -v in args else "0" for v in inner))
    replacement = fold(heads)
    return dict(format=RULE, pattern=pattern, actions=[grouped(pattern, replacement)])


COMMANDS = """config FILE | use FILE | select ID | show | expose SLOT LITERAL [end]
extract PROFILE FILE PRIVATE... [| PORT...] | simplify [DEPTH [LIMIT]]
outside LITERALS... | exists ARITY LIMIT | absent ARITY LIMIT | reset
when ID [GUARD_ROLE:LOCAL_LITERAL ...] | unless ID [GUARD_ROLE:LOCAL_LITERAL ...]
observe ID | count ID FILE [supports|disjoint [CAP]]
when-count ID supports|disjoint MIN MAX    (* for no upper bound)
window ROLES_MIN ROLES_MAX SLOTS_MIN SLOTS_MAX PORTS DIRTY | no-window ...   (* for no cap)
project ID PROFILE ROLES_MIN ROLES_MAX SLOTS_MIN SLOTS_MAX PORTS DIRTY
branch 1 | -1 -2    (use a separate | between alternatives)
delete SLOTS... | fold | search [MAX_PINS] | extend [MAX_PINS]
refine [DEPTH [LIMIT]] | check | refute FILE | transfer PROFILE
assume TEXT | unassume   (any unresolved assumption keeps a draft open)
price Q [MARK] | store ID | save FILE | quit
Empty SLOT lists are not deletions. SLOT numbers start at zero."""


class Session:
    def __init__(self):
        self.config = None
        self.entries = []
        self.pending = []
        self.tests = []
        self.assumptions = []
        self.derivation = []
        self.rule = None
        self.origin = "manual"
        self.q, self.mark = "2", "1"

    def select(self, key):
        source = next((e for e in self.entries + self.pending if e.get("id") == key), None)
        require(source is not None, "unknown rule ID")
        if "window" in source:
            self.config, self.rule, self.assumptions = None, None, []
            self.tests, self.derivation = deepcopy(source["tests"]), []
            return deepcopy(source)
        src = deepcopy(source)
        if "pattern" in src:
            p = src["pattern"]
            literals = [v for x in sorted(names(p)) for v in (x, -x)]
            self.config = dict(
                pattern=p,
                q=self.q,
                mark=self.mark,
                grammar=dict(
                    literals=literals, max_pins=min(2, len(names(p))), add=[], outside=src["outside"]
                ),
            )
            self.tests, self.assumptions, self.derivation = [], [], []
            self.rule, self.origin = None, src["origin"]
            return self.execute("show")
        self.rule, self.tests = src.get("rule"), src.get("tests", [])
        self.origin = src.get("origin", "manual")
        self.derivation = src.get("derivation", [])
        self.assumptions = src.get("assumptions", [])
        if "config" in src:
            self.config = src["config"]
        else:
            pattern = self.rule["pattern"]
            literals = [v for x in sorted(names(pattern)) for v in (x, -x)]
            add = [
                h
                for a in self.rule["actions"]
                for op, h, ids in a["emit"]
                if op == "or" and not ids and len(h) == 2 and min(h) > 0
            ]
            cap = max([1] + [len(a["pin"]) for a in self.rule["actions"]])
            grammar = dict(literals=literals, max_pins=cap, add=add, outside=src["outside"])
            self.config = dict(pattern=pattern, grammar=grammar, q=self.q, mark=self.mark)
        self.q, self.mark = str(self.config["q"]), str(self.config["mark"])
        return self.execute("show")

    def store(self, key):
        require(not any(e["id"] == key for e in self.entries), "choose a new ID")
        remaining = [e for e in self.pending if e.get("id") != key]
        reason = None
        if self.assumptions:
            reason = "unverified assumptions"
        elif not self.rule:
            reason = "missing alternative"
        else:
            result = analyze(self.config["pattern"], self.rule["actions"])
            if not (result["admissible"] and result["equivalent"]):
                reason = result
        items = self.entries.copy()
        if reason is None:
            items.append(
                entry(
                    key,
                    self.rule,
                    self.config["grammar"]["outside"],
                    self.tests,
                    self.origin,
                    self.derivation,
                )
            )
        else:
            remaining.append(
                dict(
                    id=key,
                    config=self.config,
                    rule=self.rule,
                    tests=self.tests,
                    origin=self.origin,
                    reason=reason,
                    assumptions=self.assumptions,
                )
            )
        info = library(bundle(items, remaining))
        self.entries, self.pending = deepcopy((items, remaining))
        return info

    def update(self, actions, origin="manual"):
        p = self.config["pattern"]
        rule = dict(format=RULE, pattern=p, actions=actions)
        report = analyze(p, actions)
        self.rule = rule
        self.origin = origin
        self.derivation = []
        return report

    def execute(self, line):
        args = split(line, comments=True)
        if not args:
            return
        cmd, *args = args
        if cmd == "help":
            return COMMANDS
        if cmd == "reset":
            self.__init__()
            return "reset"
        if cmd == "config":
            (path,) = args
            cfg = read(path)
            fields(cfg, "pattern", "grammar", "q", "mark")
            validate(cfg["pattern"])
            self.config, self.rule, self.tests = cfg, None, []
            self.assumptions = []
            self.derivation = []
            self.q, self.mark = str(cfg["q"]), str(cfg["mark"])
            return cfg["pattern"]
        if cmd == "extract":
            from .core import load_instance
            from .discover import extract

            profile, path, *ids = args
            k = ids.index("|") if "|" in ids else len(ids)
            p, match = extract(
                load_instance(profile, path), list(map(int, ids[:k])), list(map(int, ids[k + 1 :]))
            )
            allowed = [v for i in sorted(names(p)) for v in (i, -i)]
            self.config = dict(
                pattern=p,
                q=self.q,
                mark=self.mark,
                grammar=dict(literals=allowed, max_pins=min(2, len(names(p))), add=[], outside=[]),
            )
            self.rule, self.tests, self.assumptions, self.derivation = None, [], [], []
            return dict(pattern=p, match=match)
        if cmd == "use":
            (path,) = args
            doc = read(path)
            if doc["format"] in (RULE, "vcsp-window-family-1", "vcsp-window-1", "vcsp-impact-1"):
                doc = bundle(unpack(doc))
            library(doc)
            extra = doc["entries"]
            pending = doc["open"]
            library(bundle(self.entries + extra, self.pending + pending))
            self.entries.extend(extra)
            self.pending.extend(pending)
            return dict(entries=[x["id"] for x in self.entries], open=len(self.pending))
        if cmd == "select":
            (key,) = args
            return self.select(key)
        if cmd == "show":
            return dict(
                config=self.config,
                tests=self.tests,
                proposed=self.rule,
                derivation=self.derivation,
                entries=[e["id"] for e in self.entries],
                open=self.pending,
                assumptions=self.assumptions,
            )
        if cmd == "save":
            (path,) = args
            data = bundle(self.entries, self.pending)
            report = library(data)
            save(Path(path), data)
            return report
        if cmd == "count":
            from verifier.vcsp.counts import left

            from .core import load_instance
            from .counts import count
            from .library import profile as profile_of

            key, path, *options = args
            require(len(options) <= 2, "expected ID FILE [MODE [CAP]]")
            source = next((e for e in self.entries if e["id"] == key), None)
            require(source is not None, "unknown observation")
            f = load_instance(profile_of(source), path)
            return count(
                f,
                left(source),
                options[0] if options else "supports",
                int(options[1]) if len(options) > 1 else None,
            )
        if cmd in ("project", "window", "no-window"):
            from .windows import window

            if cmd == "project":
                key, profile, *args = args
            a, b, c, d, ports, dirty = args
            test = window(
                (int(a), int(b)),
                (int(c), int(d)),
                None if ports == "*" else int(ports),
                None if dirty == "*" else int(dirty),
            )
            if cmd == "project":
                item = projection(key, profile, test)
                result = library(bundle([*self.entries, item], self.pending))
                self.entries.append(item)
                return result
            require(self.config, "load a configuration first")
            self.tests.append(dict(window=test, exists=cmd == "window"))
            return self.tests
        require(self.config, "load a configuration first")
        cfg, p = self.config, self.config["pattern"]
        if cmd == "observe":
            (key,) = args
            item = dict(
                id=key, pattern=deepcopy(p), outside=cfg["grammar"]["outside"].copy(), origin="manual"
            )
            info = library(bundle([*self.entries, item], self.pending))
            self.entries.append(item)
            return dict(left=item, **info)
        if cmd == "assume":
            require(args, "describe the assumption")
            self.assumptions.append(" ".join(args))
            return self.assumptions
        if cmd == "unassume":
            self.assumptions = []
            return self.assumptions
        if cmd == "store":
            (key,) = args
            return self.store(key)
        if cmd == "simplify":
            from .discover import simplify

            require(len(args) <= 2, "expected [DEPTH [LIMIT]]")
            result = simplify(
                p, depth=int(args[0]) if args else 2, limit=int(args[1]) if len(args) > 1 else 500
            )
            self.rule = result.get("rule")
            self.derivation = result.get("path", [])
            self.origin = "synthesized"
            return result
        if cmd == "expose":
            pos, lit, *end = args
            require(end in ([], ["end"]), "use 'end' for the last literal")
            cfg["pattern"] = exposed(p, int(pos), int(lit), residual=not end)
            for value in (int(lit), -int(lit)):
                if value not in cfg["grammar"]["literals"]:
                    cfg["grammar"]["literals"].append(value)
            self.rule = None
            return cfg["pattern"]
        if cmd == "outside":
            cfg["grammar"]["outside"] = list(map(int, args))
            return cfg["grammar"]
        if cmd in ("exists", "absent"):
            arity, limit = map(int, args)
            self.tests.append(
                dict(
                    probe=["variable", 1, None],
                    arity=integer(arity, 1, 3),
                    limit=integer(limit),
                    exists=cmd == "exists",
                )
            )
            return self.tests
        if cmd == "when-count":
            from verifier.vcsp.counts import guard, left

            key, mode, lo, hi = args
            source = next((e for e in self.entries if e["id"] == key), None)
            require(source is not None, "unknown observation")
            test = dict(
                count=deepcopy(left(source)), mode=mode, between=[int(lo), None if hi == "*" else int(hi)]
            )
            guard(test, p["profile"])
            self.tests.append(test)
            return self.tests
        if cmd in ("when", "unless"):
            from verifier.vcsp.predicates import validate_query

            key, *links = args
            source = next((e for e in self.entries if e["id"] == key), None)
            require(source is not None, "unknown guard pattern")
            if "window" in source:
                require(not links and source["profile"] == p["profile"], "bad window reference")
                self.tests.append(dict(window=deepcopy(source["window"]), exists=cmd == "when"))
                return self.tests
            test = dict(
                pattern=deepcopy(source.get("rule", source)["pattern"]),
                outside=source["outside"].copy(),
                bind=[list(map(int, pair.split(":"))) for pair in links],
                exists=cmd == "when",
            )
            validate_query(test, p)
            self.tests.append(test)
            return self.tests
        if cmd in ("search", "extend"):
            require(cmd == "search" or self.rule, "provide a branch to keep")
            if args:
                (n,) = args
                cfg["grammar"]["max_pins"] = int(n)
            fixed = self.rule["actions"] if cmd == "extend" else ()
            result = run_local(cfg, fixed)
            if "rule" in result or not fixed:
                self.rule, self.origin = result.get("rule"), "manual" if fixed else "synthesized"
                self.derivation = []
            return result
        if cmd == "branch":
            options = [[]]
            for x in args:
                if x == "|":
                    options.append([])
                else:
                    options[-1].append(int(x))
            require(all(options), "empty alternative")
            return self.update([action(p, pins) for pins in options])
        if cmd == "delete":
            remove = list(map(int, args))
            require(remove and all(0 <= i < len(p["rows"]) for i in remove), "bad slot list")
            return self.update([action(p, keep=[i for i in range(len(p["rows"])) if i not in remove])])
        if cmd == "fold":
            return self.update(local_fold(p)["actions"], "synthesized")
        require(self.rule, "no current proposal")
        if cmd == "refine":
            from .refine import refine

            require(len(args) <= 2, "expected [DEPTH [LIMIT]]")
            verify(self.rule)
            result, paths, info = refine(
                self.rule,
                self.q,
                self.mark,
                cfg["grammar"]["outside"],
                depth=int(args[0]) if args else 2,
                limit=int(args[1]) if len(args) > 1 else 500,
            )
            library(
                bundle([entry("proposal", result, cfg["grammar"]["outside"], self.tests, self.origin, paths)])
            )
            self.rule, self.derivation = result, paths
            return dict(rule=result, **info)
        if cmd == "price":
            require(len(args) in (1, 2), "expected Q [MARK]")
            q, mark = args[0], args[1] if len(args) == 2 else self.mark
            verify(self.rule)
            info = reprice(p, self.rule["actions"], q, mark, cfg["grammar"]["outside"])
            cfg["q"], cfg["mark"] = self.q, self.mark = q, mark
            return info
        if cmd == "check":
            return analyze(p, self.rule["actions"])
        if cmd == "refute":
            from verifier.vcsp.dispatch import verify as replay

            from .refute import refute

            (path,) = args
            require(not self.assumptions, "unresolved manual assumptions")
            doc, info = refute(self.rule, cfg["grammar"]["outside"], self.tests)
            info["verification"] = replay(doc)
            save(Path(path), doc)
            return info
        if cmd == "transfer":
            (profile,) = args
            rule, info = translate(self.rule, profile)
            if info["admissible"] and info["equivalent"]:
                from verifier.vcsp.predicates import validate_query

                tests = deepcopy(self.tests)
                for test in tests:
                    if "pattern" in test:
                        guard = test["pattern"]
                        guard.update(profile=profile, weights="hard" if profile == "minones" else "*")
                    validate_query(test, rule["pattern"])
                self.tests = tests
                self.rule, self.origin = rule, "transferred"
                self.derivation = []
                cfg["pattern"], cfg["grammar"]["outside"] = rule["pattern"], []
            return info
        raise ValueError(f"unknown command {cmd}")
