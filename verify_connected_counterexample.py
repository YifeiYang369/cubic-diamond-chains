"""Independent bit-mask census of every vertex subset of the 18-vertex graph."""
from collections import Counter
from census_domination_condition import decode_graph6

GRAPH6 = 'Q}GWOGA?gB?H?C?@_?O?A??K??w'


def count_sets(graph):
    n = len(graph)
    masks = [sum(1 << u for u in neighbors) for neighbors in graph]
    good, good_with_bad, dominating = Counter(), Counter(), Counter()
    for selected in range(1 << n):
        size = selected.bit_count()
        degrees = [(neighbors & selected).bit_count() for neighbors in masks]
        if all(degrees[v] >= (2 if selected >> v & 1 else 1) for v in range(n)):
            dominating[size] += 1
        if all(degrees[v] == 2 for v in range(n) if selected >> v & 1):
            good[size] += 1
            if any(degrees[v] == 3 for v in range(n) if not selected >> v & 1):
                good_with_bad[size] += 1
    return good, good_with_bad, dominating


def main():
    good, bad, dominating = count_sets(decode_graph6(GRAPH6))
    c, gamma = max(good), min(dominating)
    assert (c, gamma, good[c], bad[c]) == (11, 12, 4, 4)
    print(f'c={c}, gamma={gamma}, maximum sets={good[c]}, '
          f'maximum sets with a bad vertex={bad[c]}, minimum dominating sets={dominating[gamma]}')


if __name__ == '__main__':
    main()
