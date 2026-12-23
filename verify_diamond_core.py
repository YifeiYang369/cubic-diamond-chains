"""Independent combination-based check of the finite core upper-bound lemma."""
from itertools import combinations

from axiom.diamond_chain import BASE_WITNESS, core


def check():
    graph = core()
    tested = 0
    for size in range(12, 19):
        for vertices in combinations(range(18), size):
            selected = set(vertices)
            tested += 1
            if all(len(graph[v] & selected) in ((1, 2) if v in (0, 2) else (2,))
                   for v in vertices):
                raise AssertionError(f'core upper bound fails: {vertices}')
    assert len(BASE_WITNESS) == 11
    assert not ({0, 2} & BASE_WITNESS)
    assert all(len(graph[v] & BASE_WITNESS) == 2 for v in BASE_WITNESS)
    assert 9 not in BASE_WITNESS and graph[9] <= BASE_WITNESS
    maximum_count = 0
    for vertices in combinations(range(18), 11):
        selected = set(vertices)
        if all(len(graph[v] & selected) in ((1, 2) if v in (0, 2) else (2,))
               for v in vertices):
            maximum_count += 1
            bad = [v for v in range(18) if v not in selected and v not in (0, 2)
                   and len(graph[v]) == 3 and graph[v] <= selected]
            assert len(bad) >= 2
    assert maximum_count == 4
    return tested


if __name__ == '__main__':
    print(f'Core upper bound verified: {check()} subsets of size at least 12')
