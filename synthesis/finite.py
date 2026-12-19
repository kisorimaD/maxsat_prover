"""Concrete products and block replacements from finite strategies."""
from .language import require
from .weighted import dispatch, holds, lift, observed, oriented, positions


def applicable(rows, domain):
    bodies = {c for c, _ in rows}
    if "signature" in domain:
        occ = positions(rows)
        signature = sorted(sorted([len(occ[x]), len(occ[-x])], reverse=True)
                           for x in set(map(abs, occ)))
        if domain["signature"] != signature:
            return False
    return (len(rows) in domain["clauses"] and
            len({abs(x) for c in bodies for x in c}) in domain["variables"] and
            (domain["repeats"] or len(rows) == len(bodies)) and
            all(len(c) <= domain["width"] and w in domain["weights"] for c, w in rows))


def canonical(rows):
    order = {v: 3**j for j, v in enumerate(sorted({abs(x) for c, _ in rows for x in c}))}
    return tuple(sorted(((tuple(sorted(c, key=abs)), w) for c, w in rows),
                        key=lambda r: (sum(order[abs(x)]*(1 if x > 0 else 2) for x in r[0]), r[1])))


def layout(rows, names):
    explicit = set(map(abs, names))
    for c, _ in rows:
        head = [j if v in c else -j for j, v in enumerate(names, 1) if v in c or -v in c]
        if head:
            yield head, [x for x in c if abs(x) not in explicit]


def images(group, names):
    columns = {}
    images = {}
    for j, x in enumerate(names):
        bits = tuple(bool(r & (1 << j)) == (x > 0) for r in group)
        if all(bits) or not any(bits):
            images[abs(x)] = bits[0]
        elif tuple(not b for b in bits) in columns:
            images[abs(x)] = -columns[tuple(not b for b in bits)]
        else:
            images[abs(x)] = columns.setdefault(bits, abs(x))
    return images


def substitute(rows, mapping):
    child = []
    offset = 0
    for clause, w in rows:
        kept = set()
        for v in clause:
            image = mapping.get(abs(v), abs(v))
            if type(image) is bool:
                if image == (v > 0):
                    break
            else:
                x = image if v > 0 else -image
                if -x in kept:
                    break
                kept.add(x)
        else:
            if kept:
                child.append((tuple(sorted(kept)), w))
            continue
        offset += w
    return offset, tuple(child)


def pair_fold(rows, names, groups):
    internal = set(map(abs, names[:2]))
    local, other = [], []
    for c, w in rows:
        if any(abs(x) in internal for x in c):
            local.append((c, w))
        else:
            other.append((c, w))
    fresh = max(abs(v) for c, _ in rows for v in c)
    offset = sum(w for _, w in local)
    for group in groups:
        head = [(fresh+abs(x)-4)*(1 if x > 0 else -1) for x in group["head"]]
        for j in group["ids"]:
            head.extend(v for v in local[j-1][0] if abs(v) not in internal)
        price = min(local[j-1][1] for j in group["ids"])
        offset -= price
        other.append((tuple(head), price))
    return offset, tuple(other), local, internal


def route(tree, rows, log, index=None):
    rows = canonical(rows)
    occ = positions(rows)
    node, x = dispatch(tree["tree"], rows, log, occ)
    names = [oriented(x, occ)]
    while node["kind"] == "observe":
        tail = list(layout(rows, names))[node["site"]][1]
        answer = "nonempty" if tail else "empty"
        if node["op"] == "expose-neighbour" and tail:
            names.append(tail[0])
            answer = [h for h, _ in layout(rows, names)]
        log("inspect", op=node["op"], site=node["site"], choice=answer)
        node = observed(node, answer, index)
    return node, rows, names


def execute(solver, rows):
    node, rows, names = route(solver.tree, rows, solver.log, solver.outcomes)
    if node["kind"] == "pair-fold":
        solver.log("action", rule="fold", groups=node["groups"])
        offset, child, block, internal = pair_fold(rows, names, node["groups"])
        require(len(child) < len(rows), "nondecreasing fold")
        value, assignment = solver.visit(child)
        return offset+value, lift(block, sorted(internal), assignment)
    solver.log("action", rule=node["op"], groups=node["groups"])
    best = None
    for group in node["groups"]:
        mapping = images(group, names)
        offset, child = substitute(rows, mapping)
        require(len(child) < len(rows), "nondecreasing substitution")
        value, assignment = solver.visit(child)
        if best is None or value+offset > best[0]:
            restore = {v: image if type(image) is bool else holds(image, assignment)
                       for v, image in mapping.items()}
            best = value+offset, assignment | restore
    return best
