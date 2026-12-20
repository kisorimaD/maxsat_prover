"""Exact binary submodular minimization, with no numerical dependencies."""

from collections import defaultdict, deque

from .core import INF, require


def minimum_cut(capacity, source, sink):
    """Edmonds-Karp. The last unsuccessful BFS gives the source side."""
    residual = defaultdict(lambda: defaultdict(int))
    for (x, y), c in capacity.items():
        require(c >= 0, "negative capacity")
        residual[x][y] += c
        residual[y][x] += 0
    flow = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            x = queue.popleft()
            for y, c in residual[x].items():
                if c and y not in parent:
                    parent[y] = x
                    queue.append(y)
        if sink not in parent:
            return flow, set(parent)
        path = []
        y = sink
        while y != source:
            x = parent[y]
            path.append((x, y))
            y = x
        delta = min(residual[x][y] for x, y in path)
        flow += delta
        for x, y in path:
            residual[x][y] -= delta
            residual[y][x] += delta


def cut(rows, variables):
    # Every feasible value is strictly below M. Use 2M off the diagonal:
    # if either diagonal entry is infinite, submodularity requires at
    # least one infinite off-diagonal entry. Thus the finite replacement
    # remains submodular even with two forbidden diagonal entries.
    tables = []
    limit = 1
    for row in rows:
        names = sorted(map(abs, row.args))
        require(1 <= len(names) <= 2, "outside binary cut domain")
        sets = [set(), set(names)]
        if len(names) == 2:
            sets = [set(), {names[1]}, {names[0]}, set(names)]
        t = [row.at(s) for s in sets]
        tables.append((names, t))
        limit += max((v for v in t if v != INF), default=0)

    source, sink = 0, -1
    offset = 0
    linear = defaultdict(int)
    capacity = defaultdict(int)
    for names, t in tables:
        x = names[0]
        if len(names) == 1:
            a, b = [v if v != INF else limit for v in t]
            offset += a
            linear[x] += b - a
        else:
            y = names[1]
            a, b, c, d = [
                v if v != INF else penalty for v, penalty in zip(t, (limit, 2 * limit, 2 * limit, limit))
            ]
            # x=0 on the source side. The arc charges (1-x)y.
            require(a + d <= b + c, "non-submodular pair")
            offset += a
            linear[x] += c - a
            linear[y] += d - c
            capacity[x, y] += b + c - a - d
    for x, c in linear.items():
        if c < 0:
            offset += c
            capacity[x, sink] -= c
        else:
            capacity[source, x] += c
    flow, zero = minimum_cut(capacity, source, sink)
    optimum = flow + offset
    return (INF if optimum >= limit else optimum), variables - zero
