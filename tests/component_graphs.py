# Adapted from weighted_maxsat_np/minones for the components profile.
from collections import Counter
from random import Random

from verifier.v2.components import require


def check_graphs(alg, trials):
    import networkx as nx

    rng = Random(2775391)
    freq = Counter()

    def trace(G, deep):
        names = list(range(1, 3 * len(G) + 1))
        rng.shuffle(names)
        rows = {v: [] for v in G}
        for v, w in G.edges:
            i = names.pop()
            rows[v].append(i)
            rows[w].append(i)
        for v in G:
            while len(rows[v]) < 3:
                rows[v].append(names.pop())
        f = alg.base.clean(rows.values())

        def visit(g, node):
            name, plan = alg.local(node)
            freq[name] += 1
            if not plan:
                return
            children = alg.transition(g, node, plan)
            for h, sub, on in children if deep else [rng.choice(children)]:
                visit(h, sub)

        visit(f, alg.initial(f))

    k = 0
    for G in nx.graph_atlas_g():
        if len(G) and max(dict(G.degree()).values()) <= 3 and nx.is_connected(G):
            k += 1
            for _ in range(4):
                trace(G, True)
    for i in range(trials):
        n = rng.randrange(2, 20) * 2
        G = nx.random_regular_graph(3, n, seed=rng)
        G.remove_edges_from(rng.sample(list(G.edges), rng.randrange(n // 4 + 1)))
        trace(G, False)
    require(
        k == 113
        and all(freq[name] for name in ("distinct", "adjacent", "triangle", "double", "circle", "cubic"))
    )
    return k, freq
