import unittest
from itertools import combinations
from exhaustive_small import cubic_graphs
from axiom.families import diamond_necklace, h_graph
from axiom.graphs import connected
from axiom.graphs import from_edges, random_cubic
from axiom.solver import solve, valid
from axiom.bruteforce import brute

class TestSolver(unittest.TestCase):
    def test_known(self):
        examples=[(4,[(i,j) for i in range(4) for j in range(i+1,4)],3), (6,[(i,j) for i in range(3) for j in range(3,6)],4), (5,[(i,(i+1)%5) for i in range(5)],5), (3,[],0)]
        for n,e,expected in examples:
            g=from_edges(n,e); s=solve(g); self.assertTrue(valid(g,s)); self.assertEqual(len(s),expected)
    def test_independent_enumeration(self):
        for n in (4,6,8,10,12):
            for seed in range(10):
                g=random_cubic(n,seed); s=solve(g)
                self.assertTrue(valid(g,s)); self.assertEqual(len(s),len(brute(g)))
    def test_all_graphs_up_to_five_vertices(self):
        for n in range(6):
            edges=list(combinations(range(n),2))
            for mask in range(1<<len(edges)):
                g=from_edges(n,[edge for i,edge in enumerate(edges) if mask>>i&1])
                answer=solve(g)
                self.assertTrue(valid(g,answer))
                self.assertEqual(len(answer),len(brute(g)))
    def test_enumerator_small(self):
        for n,expected in ((4,1),(6,70)):
            graphs=list(cubic_graphs(n))
            signatures={tuple(tuple(sorted(ns)) for ns in g) for g in graphs}
            self.assertEqual(len(signatures),expected)
            self.assertTrue(all(all(len(ns)==3 for ns in g) for g in graphs))
    def test_structural_examples(self):
        cube=from_edges(8,[(i,i^(1<<j)) for i in range(8) for j in range(3) if i<(i^(1<<j))])
        petersen=from_edges(10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])
        for g in (cube,petersen):
            s=solve(g); self.assertTrue(valid(g,s)); self.assertEqual(len(s),len(brute(g)))
    def test_published_families(self):
        cases=[(diamond_necklace(k),4*k,3*k) for k in range(2,5)]
        cases += [(h_graph(k),16+4*k,10+2*k) for k in (1,2)]
        for graph,n,expected in cases:
            self.assertEqual(len(graph),n)
            self.assertTrue(connected(graph))
            self.assertTrue(all(len(ns)==3 for ns in graph))
            answer=solve(graph)
            self.assertTrue(valid(graph,answer))
            self.assertEqual(len(answer),expected)
        self.assertEqual(len(brute(h_graph(1))),12)
        with self.assertRaises(ValueError): diamond_necklace(1)
        with self.assertRaises(ValueError): h_graph(0)
    def test_invalid(self):
        with self.assertRaises(ValueError): solve([{0}])
        self.assertFalse(valid([{1},{0}],[0,0]))
if __name__=='__main__': unittest.main()
