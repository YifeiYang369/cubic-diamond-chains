import unittest
from itertools import combinations
from exhaustive_small import cubic_graphs
from explore_domination import analyze
from axiom.target_search import find_target
from axiom.frontier import frontier_dp
from verify_h_independent import cap_a, layer, finish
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
    def test_domination_exploration(self):
        optimum,count,dom,gamma,witness,profiles=analyze(h_graph(1))
        self.assertEqual((optimum,count,dom,gamma),(12,26,0,13))
        self.assertEqual(dict(profiles),{(1,2,5,0):24,(2,0,6,0):2})
        graph=h_graph(1); selected=set(witness)
        self.assertEqual(len(selected),13)
        self.assertTrue(all(len(graph[v]&selected)>=2 for v in selected))
        self.assertTrue(all(graph[v]&selected for v in range(len(graph)) if v not in selected))
    def test_target_search(self):
        g=from_edges(4,[(i,j) for i in range(4) for j in range(i+1,4)])
        self.assertIsNotNone(find_target(g,3,forced_out=[0]))
        self.assertIsNone(find_target(g,4))
        with self.assertRaises(ValueError): find_target(g,3,forced_in=[0],forced_out=[0])
        edges=list(combinations(range(4),2))
        for mask in range(1<<len(edges)):
            graph=from_edges(4,[e for i,e in enumerate(edges) if mask>>i&1])
            for vertex in range(4):
                for target in range(5):
                    expected=any(vertex not in subset and graph[vertex]<=set(subset) and valid(graph,list(subset)) for subset in combinations(range(4),target))
                    actual=find_target(graph,target,forced_in=graph[vertex],forced_out=[vertex])
                    self.assertEqual(actual is not None,expected)
                    if actual is not None: self.assertTrue(valid(graph,actual))
        for vertex in range(20):
            self.assertIsNone(find_target(h_graph(1),12,forced_in=h_graph(1)[vertex],forced_out=[vertex]))
    def test_frontier_against_all_small_graphs(self):
        for n in range(1,6):
            edges=list(combinations(range(n),2))
            for mask in range(1<<len(edges)):
                graph=from_edges(n,[e for i,e in enumerate(edges) if mask>>i&1])
                expected={False:None, True:None}
                for size in range(n+1):
                    for subset in combinations(range(n),size):
                        chosen=set(subset)
                        if not valid(graph,list(subset)): continue
                        bad=any(len(graph[v]&chosen)==3 for v in range(n) if v not in chosen)
                        expected[bad]=size
                table,_=frontier_dp(graph)
                for bad in (False,True):
                    self.assertEqual(table.get(((),bad)),expected[bad])
    def test_frontier_family_values(self):
        graph=h_graph(1)
        witness=next((subset for subset in combinations(range(20),11)
                      if valid(graph,list(subset)) and any(graph[v]<=set(subset) for v in range(20) if v not in subset)),None)
        self.assertIsNotNone(witness)
        for v in range(20):
            self.assertIsNone(find_target(graph,12,forced_in=graph[v],forced_out=[v]))
        for k in (1,2,3,4):
            table,_=frontier_dp(h_graph(k))
            self.assertEqual(table[((),False)],2*k+10)
            self.assertEqual(table[((),True)],2*k+9)
    def test_independent_block_verifier(self):
        table=cap_a()
        for k in range(1,5):
            table=layer(table)
            graph=h_graph(k+1)
            _,snap=frontier_dp(graph,capture=(4+4*k,))
            self.assertEqual(table,snap[4+4*k][1])
            self.assertEqual(finish(table),{False:2*k+10,True:2*k+9})
    def test_explicit_bad_vertex_construction(self):
        for k in range(1,11):
            graph=h_graph(k)
            # a1, strand vertices u1 and u2 in layers 0..k, then p1,p2.
            selected={0,2,3}
            for i in range(1,k+1): selected.update((5+4*(i-1),6+4*(i-1)))
            tail=5+4*k
            selected.update((tail,tail+1,tail+6,tail+7,tail+9,tail+10))
            self.assertEqual(len(selected),2*k+9)
            self.assertTrue(valid(graph,list(selected)))
            self.assertNotIn(tail+3,selected)
            self.assertTrue(graph[tail+3]<=selected)
    def test_invalid(self):
        with self.assertRaises(ValueError): solve([{0}])
        self.assertFalse(valid([{1},{0}],[0,0]))
if __name__=='__main__': unittest.main()
