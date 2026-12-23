import unittest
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
    def test_invalid(self):
        with self.assertRaises(ValueError): solve([{0}])
        self.assertFalse(valid([{1},{0}],[0,0]))
if __name__=='__main__': unittest.main()
