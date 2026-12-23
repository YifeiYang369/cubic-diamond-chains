"""Reproduce the core bound and finite examples for the diamond-chain theorem."""
import csv
import json
from collections import Counter
from pathlib import Path

from axiom.diamond_chain import BOUNDARY, chain_graph, core, witness
from axiom.graphs import connected
from axiom.solver import solve, valid


def core_histogram():
    graph = core()
    neighbor_masks = [sum(1 << v for v in neighbors) for neighbors in graph]
    counts = Counter()
    for selected in range(1 << len(graph)):
        for v, neighbors in enumerate(neighbor_masks):
            if selected >> v & 1:
                degree = (neighbors & selected).bit_count()
                if degree not in ((1, 2) if v in BOUNDARY else (2,)):
                    break
        else:
            counts[selected.bit_count()] += 1
    return dict(sorted(counts.items()))


def core_maximum_bad_counts():
    graph = core()
    masks = [sum(1 << v for v in neighbors) for neighbors in graph]
    result = []
    for selected in range(1 << len(graph)):
        if selected.bit_count() != 11:
            continue
        if all((masks[v] & selected).bit_count() in ((1, 2) if v in BOUNDARY else (2,))
               for v in range(18) if selected >> v & 1):
            bad = [v for v in range(18) if v not in BOUNDARY and not selected >> v & 1
                   and len(graph[v]) == 3 and masks[v] & selected == masks[v]]
            result.append(dict(selected=[v for v in range(18) if selected >> v & 1],
                               internal_bad=bad))
    return result


def main():
    histogram = core_histogram()
    assert max(histogram) == 11
    folder = Path(__file__).resolve().parent / 'results'
    (folder / 'diamond_chain_core_histogram.json').write_text(
        json.dumps(histogram, indent=2) + '\n', encoding='utf-8')
    maximizers = core_maximum_bad_counts()
    assert len(maximizers) == 4 and all(len(item['internal_bad']) >= 2 for item in maximizers)
    (folder / 'diamond_chain_core_maxima.json').write_text(
        json.dumps(maximizers, indent=2) + '\n', encoding='utf-8')
    rows = []
    for k in range(5):
        graph = chain_graph(k)
        selected = witness(k)
        optimum = len(solve(graph))
        assert connected(graph) and all(len(neighbors) == 3 for neighbors in graph)
        assert optimum == 11 + 3*k == len(selected) and valid(graph, selected)
        assert 9 not in selected and graph[9] <= set(selected)
        rows.append(dict(k=k, n=len(graph), optimum=optimum, bad_vertex=9,
                         witness=json.dumps(selected, separators=(',', ':'))))
        print(f'k={k}, n={len(graph)}, c={optimum}, bad vertex=9', flush=True)
    with (folder / 'diamond_chain_examples.csv').open('w', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


if __name__ == '__main__':
    main()
