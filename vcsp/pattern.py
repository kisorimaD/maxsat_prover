"""The local language shared by search, execution and replay.

Positions are zero-based. Positive names are variables. Input names outside
private are boundary ports. Extra output names denote fresh selectors.
A tail is a typed opaque expression with a lower and optional upper width.
A repeated tail name denotes the same expression (not a fresh argument).
"""

from .core import PROFILES, fields, integer, literals, require

RULE = "vcsp-transition-1"
LIMIT = 18


def names(pattern):
    return {abs(lit) for _, body, _ in pattern["rows"] for lit in body}


def new_names(pattern, action):
    return {abs(x) for _, head, _ in action["emit"] for x in head} - names(pattern)


def validate(pattern):
    fields(pattern, "profile", "private", "rows", "tails", "weights")
    p, rows, tails = pattern["profile"], pattern["rows"], pattern["tails"]
    require(p in PROFILES and type(rows) is list and rows and type(tails) is dict, "bad pattern")
    private = pattern["private"]
    require(
        type(private) is list and all(integer(v, 1) for v in private) and len(set(private)) == len(private),
        "bad internal variables",
    )
    used = {}
    for row in rows:
        require(type(row) is list and len(row) == 3 and type(row[1]) is list, "bad slot")
        op, body, t = row
        require(op == "or" or (op == "and" and p == "signed"), "input operator outside profile")
        require(len(set(map(abs, literals(body)))) == len(body), "normalize repeated variable first")
        if t is not None:
            require(
                type(t) is str and t and t in tails and used.setdefault(t, op) == op,
                "tail not declared or incompatible operator",
            )
            require(type(tails[t]) is list and len(tails[t]) == 2, "bad tail width range")
            lo, hi = tails[t]
            integer(lo)
            if hi is not None:
                integer(hi, lo)
        else:
            hi = 0
        if p == "minones":
            require(hi is not None and len(body) + hi <= 3, "input exceeds width three")
    require(set(used) == set(tails), "unused tail")
    require(set(private) <= names(pattern), "unbound private variable")
    require(len(names(pattern)) + len(tails) <= LIMIT, "pattern truth-table limit")
    w = pattern["weights"]
    if p == "minones":
        require(w == "hard", "expected hard costs")
    elif w == "layer":
        # The unspent weight stays on the original gate. Its assignment
        # must agree with the equal-weight part for every public row.
        require(not private, "a residual weight requires every source variable to be public")
    else:
        require(
            w == "*" or (type(w) is list and len(w) == len(rows) and all(integer(v, 1) for v in w)),
            "expected independent positive weights or a weight vector",
        )


def positions(sequence, n):
    require(
        type(sequence) is list
        and all(integer(i, 0, n - 1) >= 0 for i in sequence)
        and len(set(sequence)) == len(sequence),
        "bad position list",
    )


def validate_action(pattern, action):
    """Check syntax. Return whether the result stays in the profile language."""
    fields(action, "pin", "keep", "emit")
    rows = pattern["rows"]
    pin = action["pin"]
    require(
        type(pin) is list
        and len(set(map(abs, literals(pin)))) == len(pin)
        and set(map(abs, pin)) <= names(pattern),
        "inconsistent or unknown pin",
    )
    positions(action["keep"], len(rows))
    require(type(action["emit"]) is list, "bad output gates")
    legal = True
    for row in action["emit"]:
        require(type(row) is list and len(row) == 3 and type(row[1]) is list, "bad output row")
        op, body, group = row
        literals(body)
        positions(group, len(rows))
        require(op in ("or", "and") and all(rows[i][0] == op for i in group), "incompatible tail type")
        require(group or pattern["profile"] == "minones", "missing weight source")
        if pattern["profile"] == "minones":
            width = len(body) + sum(pattern["tails"][rows[i][2]][1] for i in group if rows[i][2])
            legal &= op == "or" and width <= 3
    require(
        len(names(pattern)) + len(new_names(pattern, action)) + len(pattern["tails"]) <= LIMIT,
        "output truth-table limit",
    )
    return legal


def action(pattern, pin=(), *, keep=None, emit=()):
    if keep is None:
        keep = range(len(pattern["rows"]))
    return dict(pin=list(pin), keep=list(keep), emit=list(emit))


def template(profile, rows, private, *, widths=None, weights=None):
    """Construct an explicit (no opaque tails by default) local fragment."""
    data = dict(
        profile=profile,
        private=list(private),
        rows=rows,
        tails=widths or {},
        weights=weights if weights is not None else "hard" if profile == "minones" else "*",
    )
    validate(data)
    return data


def head_template(profile, heads, *, dirty=True):
    from .pairs import decode

    tails, rows = {}, []
    for i, h in enumerate(heads):
        tag = f"t{i}"
        args = decode(h)
        tails[tag] = [int(dirty), 3 - len(args) if profile == "minones" else None]
        rows.append(["or", args, tag])
    return template(profile, rows, [1, 2], widths=tails)


def grouped(pattern, replacement):
    from .pairs import decode

    start = max(names(pattern), default=0) + 1
    return action(
        pattern,
        keep=[],
        emit=[["or", decode(h, start), list(g)] for h, g in zip(replacement["heads"], replacement["groups"])],
    )


def exposed(pattern, position, literal, *, residual=True):
    """Specialize a slot by revealing an external literal in its tail.

    When a tail is shared all its occurrences are exposed together. This
    describes a subfamily. It does not assert that other cases are impossible.
    """
    from copy import deepcopy

    p = deepcopy(pattern)
    integer(position, 0, len(p["rows"]) - 1)
    literals([literal])
    require(abs(literal) not in p["private"], "private name hidden in tail")
    t = p["rows"][position][2]
    require(t is not None, "no opaque tail")
    lo, hi = p["tails"][t]
    require(hi is None or hi > 0, "cannot expose an empty tail")
    if residual:
        p["tails"][t] = [max(lo - 1, 0), None if hi is None else hi - 1]
    else:
        require(lo <= 1, "tail requires more literals")
        del p["tails"][t]
    for row in p["rows"]:
        if row[2] == t:
            row[1].append(literal)
            if not residual:
                row[2] = None
    validate(p)
    return p


def validate_window(spec):
    fields(spec, "roles", "slots", "ports", "dirty")
    for name in ("roles", "slots"):
        require(type(spec[name]) is list, "expected inclusive interval")
        lo, hi = spec[name]
        integer(lo, 1)
        integer(hi, lo, 10 if name == "roles" else None)
    for name in ("ports", "dirty"):
        if spec[name] is not None:
            integer(spec[name])


def window_key(spec):
    """Hashable form used for memoized finite-state calculations."""
    validate_window(spec)
    return (*spec["roles"], *spec["slots"], spec["ports"], spec["dirty"])
