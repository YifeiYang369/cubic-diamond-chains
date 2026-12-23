import unittest

from census_domination_condition import decode_graph6, independent_strict_check
from explore_domination_condition import dominating_at_size, is_dominating
from axiom.graphs import connected, from_edges
from verify_connected_counterexample import count_sets


class TestCensus(unittest.TestCase):
    def test_connected_counterexample(self):
        graph = decode_graph6('Q}GWOGA?gB?H?C?@_?O?A??K??w')
        self.assertTrue(connected(graph))
        self.assertTrue(all(len(neighbors) == 3 for neighbors in graph))
        bad = independent_strict_check(graph, 11)
        self.assertIsNotNone(bad)
        self.assertEqual(sorted(graph[9]), [6, 8, 12])
        witness = [4,5,6,7,8,10,12,13,14,15,17]
        self.assertTrue(all(len(graph[v] & set(witness)) == 2 for v in witness))
        self.assertTrue(graph[9] <= set(witness))
        dominating = dominating_at_size(graph, 12)
        self.assertEqual(len(dominating), 12)
        self.assertTrue(is_dominating(graph, dominating))
        good, bad, dominating_counts = count_sets(graph)
        self.assertEqual((max(good), min(dominating_counts), good[11], bad[11]),
                         (11, 12, 4, 4))

    def test_graph6_decoding_and_validation(self):
        self.assertEqual(decode_graph6('C~'),
                         from_edges(4, [(u, v) for u in range(4) for v in range(u+1, 4)]))
        self.assertEqual(decode_graph6('C?'), from_edges(4, []))
        for bad in ('', 'C', 'C~?', 'B@', '~????'):
            with self.assertRaises(ValueError):
                decode_graph6(bad)
