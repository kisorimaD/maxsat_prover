"""A common boundary representation for both signs of units and matching blocks."""

import unittest
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import product

from tests.vcsp_offers import instance, optimum, split_graphs
from vcsp.edge import bipartite, close, dual, maximum, terminal
from vcsp.offers import (
    compile_formula,
    layouts,
    project_edges,
    replace,
    simplify,
    unroll,
)
from verifier.vcsp.edge import check, check_dual


class Offers(unittest.TestCase):
    def test_arbitrary_two_port_prices(self):
        regions = layouts()
        graph = {(1, 3): 11, (2, 4): 6, (1, 2): 7}
        for a in range(9):
            for b, c in product(range(a + 1), repeat=2):
                table = [5, 5 + b, 5 + c, 5 + a]
                out, owned, shift, _ = replace(graph, (1, 2), table, 0, regions, True)
                self.assertLessEqual(len(owned), 2)
                for external in ((), (1,), (2,), (1, 2)):

                    def best(raw):
                        return optimum({e: w for e, w in raw.items() if set(e).isdisjoint(external)})

                    raw = 0
                    for mask in range(4):
                        blocked = {v for v in (1, 2) if mask >> (v - 1) & 1}
                        if not blocked.isdisjoint(external):
                            continue
                        raw = max(
                            raw,
                            table[mask]
                            + best({e: w for e, w in graph.items() if set(e).isdisjoint(blocked)}),
                        )
                    # Supplying an unavailable endpoint externally also
                    # pays that endpoint's debit, just like a competing edge.
                    _, _, _, shifts = replace({}, (1, 2), table, 0, regions, True)
                    self.assertEqual(raw, best(out) + shift - sum(shifts[i] for i in external))

    def test_prices_and_damage(self):
        schedule = terminal()
        edge = Fraction(schedule["edge"])
        limit = Fraction(schedule["vertices"][-1])
        self.assertEqual(check(schedule, limit, edge / limit, Fraction(1))["boundary_rows"], 8)
        for change in (
            lambda d: d["regions"].pop(),
            lambda d: d["regions"][1][0].__setitem__(0, 1),
            lambda d: d["regions"][0][3].__setitem__(0, 1),
            lambda d: d["vertices"].__setitem__(3, "1"),
            lambda d: d.update(edge="1.001"),
        ):
            bad = deepcopy(schedule)
            change(bad)
            self.assertRaises(ValueError, check, bad, limit, edge / limit, Fraction(1))

    def test_terminal_saturates_throughout_the_search_range(self):
        previous = None
        for cents in range(102, 201):
            available = Fraction(cents, 100) + Fraction(1, 10**13)
            strategy = terminal(available)
            edge = Fraction(strategy["edge"])
            prices = list(map(Fraction, strategy["vertices"]))
            self.assertLessEqual(len(prices), 64)
            self.assertEqual(edge, Fraction(cents, 100))
            self.assertEqual(prices[-2], prices[-1])
            if previous is not None:
                self.assertLessEqual(prices[-1], previous)
            previous = prices[-1]
            cap = max(prices[-1], available)
            checked = check(strategy, cap, available / cap, 1)
            self.assertEqual(checked["pairs"], (len(prices) - 3) * (len(prices) - 2) // 2)
            for p in range(3, len(prices) - 1):
                square = prices[p - 1] ** 2 / edge + 1 / edge ** (2 * p - 1)
                self.assertLess((prices[p] - Fraction(1, 10**12)) ** 2, square)
                self.assertGreaterEqual(prices[p] ** 2, square)

    def test_two_port_cases_exhaustively(self):
        stats = Counter()
        for weights in product((1, 2, 7), repeat=4):
            graph = dict(zip(((0, 1), (1, 2), (2, 3), (0, 3)), weights))
            table, chosen = project_edges(graph, (0, 3))
            self.assertEqual(table[0], weights[1])
            for i, edges in enumerate(chosen):
                self.assertEqual(table[i], sum(graph[e] for e in edges))
            residual, offset, frames = simplify(graph, layouts(), stats, True)
            self.assertFalse(residual)
            edges, _ = unroll(frames, set())
            self.assertEqual(sum(graph[e] for e in edges), offset)
            self.assertEqual(offset, optimum(graph))

    def test_mixed_unit_orientations(self):
        schedule = terminal()
        stats = Counter()
        for kinds in [(0,) * 6, (1,) * 6, (2,) * 6, (1, 2, 1, 0, 0, 2), (0, 1, 2, 2, 0, 0)]:
            f = instance(kinds)
            graph, base, _ = compile_formula(f, schedule["regions"], True)
            value, ones = close(f, schedule, stats, True)
            self.assertEqual(base - optimum(graph), value)
            self.assertEqual(value, f.value(ones))
            self.assertEqual(value, f.optimum()[0])
        self.assertTrue(all(stats[t] for t in ("pair-splits", "pair-bipartite", "pair-project-2")))

    def test_augmentations_have_an_independent_dual(self):
        split_graphs((0, 1), Counter())
        # The best single link has to be replaced by two smaller links.
        links = {(0, 2): 11, (0, 3): 9, (1, 2): 9}
        left = {0, 1}
        selected = bipartite(links, left)
        self.assertEqual(selected, {(0, 3), (1, 2)})
        prices = dual(links, left, selected)
        check_dual(links, selected, prices)
        prices[0] += 1
        self.assertRaises(ValueError, check_dual, links, selected, prices)

    def test_parallel_path_at_a_direct_edge(self):
        graph = {(0, 1): 10, (0, 2): 4, (1, 2): 5, (0, 3): 10, (1, 4): 9, (0, 4): 1, (1, 3): 2, (3, 4): 6}
        stats = Counter()
        chosen = maximum(graph, terminal(), stats, True)
        self.assertEqual(sum(graph[e] for e in chosen), optimum(graph))
        self.assertGreater(stats["pair-project-2"], 0)


if __name__ == "__main__":
    unittest.main()
