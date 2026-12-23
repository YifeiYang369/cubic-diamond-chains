import unittest

from explore_generalization import cases, evaluate


class TestGeneralizationExamples(unittest.TestCase):
    def test_counterexamples(self):
        rows = [evaluate(*case) for case in cases()]
        self.assertEqual([(row['n'], row['girth'], row['optimum']) for row in rows],
                         [(8, 4, 6), (10, 4, 7), (12, 5, 9)])
        self.assertLess(4 * rows[1]['optimum'], 3 * rows[1]['n'])
