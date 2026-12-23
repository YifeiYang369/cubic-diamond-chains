"""Standalone exhaustive verification of the finite lemma in the paper."""
from itertools import combinations

EDGES = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,5),(4,6),
         (5,7),(6,8),(6,9),(7,10),(7,11),(8,9),(8,10),(9,12),(10,11),
         (11,13),(12,13),(12,14),(13,15),(14,16),(14,17),(15,16),
         (15,17),(16,17)]
EXPECTED = {
    (0,2,3,4,5,8,9,10,11,12,13): (1,6,7),
    (1,2,3,4,5,8,9,10,11,12,13): (6,7),
    (4,5,6,7,8,10,12,13,14,15,16): (9,11,17),
    (4,5,6,7,8,10,12,13,14,15,17): (9,11,16),
}

def main():
    core = [set() for _ in range(18)]
    assert len(set(EDGES)) == 27 and (0,2) in EDGES
    for a,b in EDGES:
        if (a,b) != (0,2):
            core[a].add(b)
            core[b].add(a)
    assert all(len(core[v]) == (2 if v in (0,2) else 3) for v in range(18))
    result = {}
    tested = 0
    for size in range(11,19):
        for vertices in combinations(range(18),size):
            tested += 1
            selected = set(vertices)
            if all(len(core[v] & selected) in ((1,2) if v in (0,2) else (2,))
                   for v in vertices):
                assert size == 11, ("upper bound fails", vertices)
                result[vertices] = tuple(v for v in range(18)
                                         if v not in selected and v not in (0,2)
                                         and core[v] <= selected)
    assert result == EXPECTED, (result, EXPECTED)
    witness = set(next(v for v in EXPECTED if 16 in v and 0 not in v))
    assert witness.isdisjoint({0,2})
    assert all(len(core[v] & witness) == 2 for v in witness)
    print(f"Verified {tested} subsets of size at least 11; four maxima match.")

if __name__ == "__main__":
    main()
