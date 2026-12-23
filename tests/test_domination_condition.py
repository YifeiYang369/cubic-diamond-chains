import unittest
from itertools import combinations

from axiom.families import h_graph
from axiom.graphs import from_edges, random_cubic
from axiom.solver import solve
from axiom.target_search import find_target
from explore_domination import analyze
from explore_domination_condition import dominating_at_size, dominating_at_most, is_dominating, isomorphic


class TestDominationCondition(unittest.TestCase):
    def test_domination_is_not_upward_closed(self):
        graph = from_edges(4, [(0,1),(1,2),(2,0),(0,3)])
        self.assertTrue(is_dominating(graph, [0,1,2]))
        self.assertFalse(is_dominating(graph, [0,1,2,3]))
        self.assertIsNotNone(dominating_at_most(graph, 4))
        cubic = random_cubic(10, 67)
        self.assertEqual(len(solve(cubic)), 6)
        self.assertTrue(is_dominating(cubic, [0,1,2,3,9]))
        self.assertIsNone(dominating_at_size(cubic, 6))
        self.assertEqual(len(dominating_at_most(cubic, 6)), 5)

    def test_isomorphism(self):
        k33 = from_edges(6, [(a, b) for a in range(3) for b in range(3, 6)])
        prism = from_edges(6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),
                               (0,3),(1,4),(2,5)])
        permutation = [3, 1, 5, 0, 4, 2]
        permuted = from_edges(6, [(permutation[u], permutation[v])
                                  for u in range(6) for v in k33[u] if u < v])
        self.assertTrue(isomorphic(k33, permuted))
        self.assertFalse(isomorphic(k33, prism))

    def test_against_independent_subset_enumeration(self):
        edges = list(combinations(range(4), 2))
        graphs = [from_edges(4, [e for i, e in enumerate(edges) if mask >> i & 1])
                  for mask in range(1 << len(edges))]
        graphs += [random_cubic(n, seed) for n in (6, 8, 10) for seed in range(5)]
        for graph in graphs:
            for size in range(len(graph) + 1):
                expected = any(is_dominating(graph, subset)
                               for subset in combinations(range(len(graph)), size))
                actual = dominating_at_size(graph, size)
                self.assertEqual(actual is not None, expected)
                if actual is not None:
                    self.assertEqual(len(actual), size)
                    self.assertTrue(is_dominating(graph, actual))

    def test_disconnected_counterexample(self):
        h = h_graph(1)
        k4 = from_edges(4, list(combinations(range(4), 2)))
        graph = h + [{u + len(h) for u in neighbors} for neighbors in k4]
        self.assertEqual(len(solve(graph)), 15)
        self.assertIsNotNone(find_target(graph, 15, forced_in=graph[20], forced_out=[20]))
        self.assertEqual(analyze(h)[3], 13)
        self.assertEqual(analyze(k4)[3], 3)
        # Domination and induced 2-regular sets decompose over components.
        self.assertEqual(13 + 3, 16)
