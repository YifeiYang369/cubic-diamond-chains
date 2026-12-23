"""Reproduce small counterexamples to proposed generalizations of the H(k) property."""
import csv
import json
from pathlib import Path

from axiom.bruteforce import brute
from axiom.graphs import connected, from_edges
from axiom.solver import solve, valid
from axiom.target_search import find_target


def cases():
    cube = [(i, i ^ (1 << j)) for i in range(8) for j in range(3)
            if i < (i ^ (1 << j))]
    ten = [(0,2),(0,6),(0,9),(1,2),(1,3),(1,5),(2,4),(3,7),
           (3,9),(4,6),(4,7),(5,7),(5,8),(6,8),(8,9)]
    twelve = [(0,2),(0,3),(0,6),(1,3),(1,5),(1,9),(2,7),(2,9),
              (3,4),(4,7),(4,8),(5,6),(5,8),(6,11),(7,11),
              (8,10),(9,10),(10,11)]
    return [('cube', 8, cube), ('random_n10_seed28', 10, ten),
            ('random_n12_seed986', 12, twelve)]


def girth(graph):
    """Shortest cycle length, by breadth-first search from each vertex."""
    n = len(graph)
    best = n + 1
    for root in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[root] = 0
        queue = [root]
        for v in queue:
            for u in graph[v]:
                if dist[u] < 0:
                    dist[u] = dist[v] + 1
                    parent[u] = v
                    queue.append(u)
                elif parent[v] != u:
                    best = min(best, dist[v] + dist[u] + 1)
    return best if best <= n else None


def evaluate(name, n, edges):
    graph = from_edges(n, edges)
    assert connected(graph) and all(len(adj) == 3 for adj in graph)
    optimum = len(solve(graph))
    independently_checked = len(brute(graph))
    assert optimum == independently_checked
    for v in range(n):
        witness = find_target(graph, optimum, forced_in=graph[v], forced_out=[v])
        if witness is not None:
            assert len(witness) == optimum and valid(graph, witness)
            assert v not in witness and graph[v] <= set(witness)
            return dict(case=name, n=n, girth=girth(graph), optimum=optimum,
                        independent_optimum=independently_checked, bad_vertex=v,
                        witness=json.dumps(witness, separators=(',', ':')),
                        edges=json.dumps(edges, separators=(',', ':')))
    raise AssertionError(f'{name} has no maximum set with a bad vertex')


def main():
    rows = [evaluate(*case) for case in cases()]
    path = Path(__file__).resolve().parent / 'results' / 'generalization_counterexamples.csv'
    with path.open('w', encoding='utf-8', newline='') as file:
        writer = csv.DictWriter(file, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print(f"{row['case']}: n={row['n']}, girth={row['girth']}, "
              f"maximum={row['optimum']}, bad vertex={row['bad_vertex']}")


if __name__ == '__main__':
    main()
