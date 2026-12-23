import unittest

from axiom.bruteforce import brute
from audit_diamond_encoding import audit
from axiom.diamond_chain import BASE_EDGES, chain_graph, core, witness
from axiom.graphs import connected
from axiom.solver import solve, valid
from census_domination_condition import decode_graph6
from diamond_chain_experiment import core_histogram, core_maximum_bad_counts
from explore_domination_condition import dominating_at_size, is_dominating
from verify_diamond_core import check


class TestDiamondChain(unittest.TestCase):
    def test_base_transcription_and_core_bound(self):
        graph = decode_graph6('Q}GWOGA?gB?H?C?@_?O?A??K??w')
        self.assertEqual(graph, chain_graph(0))
        self.assertEqual(sum(len(adj) for adj in graph), 2*len(BASE_EDGES))
        self.assertEqual(max(core_histogram()), 11)
        maxima = core_maximum_bad_counts()
        self.assertEqual(len(maxima), 4)
        self.assertTrue(all(len(item['internal_bad']) >= 2 for item in maxima))
        self.assertEqual(check(), sum(__import__('math').comb(18, k) for k in range(12,19)))
        self.assertEqual(len(brute(graph)), 11)

    def test_chain_examples(self):
        for k in range(4):
            graph = chain_graph(k)
            selected = witness(k)
            self.assertTrue(connected(graph))
            self.assertTrue(all(len(adj) == 3 for adj in graph))
            self.assertEqual(len(solve(graph)), 11+3*k)
            self.assertEqual(len(selected), 11+3*k)
            self.assertTrue(valid(graph, selected))
            self.assertTrue(graph[9] <= set(selected))
        with self.assertRaises(ValueError):
            chain_graph(-1)
        dominating = dominating_at_size(chain_graph(2), 17)
        self.assertIsNotNone(dominating)
        self.assertTrue(is_dominating(chain_graph(2), dominating))

    def test_graph_encoding_small_selections(self):
        for k in range(4):
            self.assertEqual(audit(k, range(128)), 128)
