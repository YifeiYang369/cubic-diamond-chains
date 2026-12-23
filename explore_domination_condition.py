"""Screen a candidate condition; a sample is not an exhaustive graph census."""
import csv
from itertools import combinations
from pathlib import Path

from axiom.bruteforce import brute
from axiom.graphs import connected, random_cubic
from axiom.solver import solve, valid
from axiom.target_search import find_target


def dominating_at_size(graph, target):
    """Find a (1,2)-dominating set of exactly target size, or prove none exists."""
    n = len(graph)
    if not 0 <= target <= n:
        return None
    state = [-1] * n

    def search():
        chosen, unknown = state.count(1), state.count(-1)
        if chosen > target or chosen + unknown < target:
            return None
        for v in range(n):
            possible = sum(state[u] != 0 for u in graph[v])
            if state[v] == 1 and possible < 2:
                return None
            if state[v] != 1 and possible < 1:
                return None
        if unknown == 0:
            return [v for v in range(n) if state[v] == 1]
        v = max((v for v in range(n) if state[v] == -1),
                key=lambda v: sum(state[u] != -1 for u in graph[v]))
        for value in (1, 0):
            state[v] = value
            answer = search()
            if answer is not None:
                state[v] = -1
                return answer
        state[v] = -1
        return None

    return search()


def is_dominating(graph, selected):
    selected = set(selected)
    return all(len(graph[v] & selected) >= (2 if v in selected else 1)
               for v in range(len(graph)))


def dominating_at_most(graph, limit):
    """Try every permitted size: (1,2)-domination is not upward closed."""
    for size in range(min(limit, len(graph)), -1, -1):
        witness = dominating_at_size(graph, size)
        if witness is not None:
            return witness
    return None


def screen(graph):
    """Return c, bad maximum witness, and a dominating set of size at most c."""
    optimum = len(solve(graph))
    bad = None
    for v in range(len(graph)):
        witness = find_target(graph, optimum, forced_in=graph[v], forced_out=[v])
        if witness is not None:
            assert valid(graph, witness) and v not in witness and graph[v] <= set(witness)
            bad = v
            break
    dominating = dominating_at_most(graph, optimum)
    assert dominating is None or (len(dominating) <= optimum and is_dominating(graph, dominating))
    return optimum, bad, dominating


def independently_check_strict_case(graph, optimum, bad):
    """Exhaust all optimum-sized subsets and independently recompute c."""
    assert len(brute(graph)) == optimum
    found_bad = False
    for size in range(optimum + 1):
        for subset in combinations(range(len(graph)), size):
            assert not is_dominating(graph, subset)
    for subset in combinations(range(len(graph)), optimum):
        chosen = set(subset)
        if all(len(graph[v] & chosen) == 2 for v in subset):
            found_bad |= any(graph[v] <= chosen for v in range(len(graph)) if v not in chosen)
    assert found_bad == (bad is not None)


def isomorphic(left, right):
    """Exact adjacency-preserving bijection search for the small strict cases."""
    if len(left) != len(right):
        return False
    n = len(left)
    mapping = {}
    unused = set(range(n))

    def search():
        if len(mapping) == n:
            return True
        v = max((v for v in range(n) if v not in mapping),
                key=lambda v: sum(u in mapping for u in left[v]))
        for w in sorted(unused):
            if len(left[v]) != len(right[w]):
                continue
            if all((u in left[v]) == (mapped in right[w])
                   for u, mapped in mapping.items()):
                mapping[v] = w
                unused.remove(w)
                if search():
                    return True
                unused.add(w)
                del mapping[v]
        return False

    return search()


def main():
    rows = []
    for n in (10, 12, 14, 16):
        strict_representatives = []
        for seed in range(300):
            graph = random_cubic(n, seed)
            if not connected(graph):
                continue
            optimum, bad, dominating = screen(graph)
            independent = dominating is None and n <= 12
            if independent:
                independently_check_strict_case(graph, optimum, bad)
            class_seed = ''
            if dominating is None:
                for representative_seed, representative in strict_representatives:
                    if isomorphic(graph, representative):
                        class_seed = representative_seed
                        break
                else:
                    class_seed = seed
                    strict_representatives.append((seed, graph))
            rows.append(dict(n=n, seed=seed, optimum=optimum,
                             bad_maximum=int(bad is not None),
                             dominating_at_or_below_optimum=int(dominating is not None),
                             independent_strict_case_check=int(independent),
                             strict_class_representative_seed=class_seed))
        sample = [row for row in rows if row['n'] == n]
        strict = [row for row in sample if not row['dominating_at_or_below_optimum']]
        print(f"n={n}: connected={len(sample)}, strict gap={len(strict)}, "
              f"strict gap and bad maximum={sum(row['bad_maximum'] for row in strict)}, "
              f"strict isomorphism classes={len(strict_representatives)}", flush=True)
    path = Path(__file__).resolve().parent / 'results' / 'domination_condition_sample.csv'
    with path.open('w', encoding='utf-8', newline='') as file:
        writer = csv.DictWriter(file, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


if __name__ == '__main__':
    main()
