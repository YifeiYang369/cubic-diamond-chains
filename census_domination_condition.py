"""Screen House of Graphs connected cubic catalogs; source lists stay external."""
import argparse
import csv
import hashlib
import json
from itertools import combinations
from pathlib import Path
from urllib.request import urlopen

from axiom.bruteforce import brute
from axiom.graphs import connected, from_edges
from axiom.solver import solve, valid
from axiom.target_search import find_target
from explore_domination_condition import dominating_at_most, is_dominating


COUNTS = {10: 19, 12: 85, 14: 509, 16: 4060, 18: 41301}
BASE = 'https://houseofgraphs.org/data/cubics/cub{}.g6'
RESULTS = Path(__file__).resolve().parent / 'results'


def decode_graph6(record):
    """Decode a short graph6 record (n <= 62), rejecting malformed input."""
    values = [ord(ch) - 63 for ch in record]
    if not values or any(x < 0 or x > 63 for x in values) or values[0] == 63:
        raise ValueError('invalid or unsupported graph6 record')
    n = values[0]
    bits = n * (n - 1) // 2
    if len(values) != 1 + (bits + 5) // 6:
        raise ValueError('incorrect graph6 length')
    packed = values[1:]
    if bits % 6 and packed[-1] & ((1 << (6 - bits % 6)) - 1):
        raise ValueError('nonzero graph6 padding')
    edges = []
    pos = 0
    for v in range(1, n):
        for u in range(v):
            if packed[pos // 6] & (1 << (5 - pos % 6)):
                edges.append((u, v))
            pos += 1
    return from_edges(n, edges)


def independent_strict_check(graph, optimum):
    """Subsets independently verify c, the strict gap, and all maximum sets."""
    assert len(brute(graph)) == optimum
    bad_witness = None
    for size in range(optimum + 1):
        for subset in combinations(range(len(graph)), size):
            if is_dominating(graph, subset):
                raise AssertionError('dominating set found at the claimed strict gap')
    for subset in combinations(range(len(graph)), optimum):
        chosen = set(subset)
        if all(len(graph[v] & chosen) == 2 for v in subset):
            bad = next((v for v in range(len(graph))
                        if v not in chosen and graph[v] <= chosen), None)
            if bad is not None:
                bad_witness = (bad, list(subset))
    return bad_witness


def run(n):
    url = BASE.format(n)
    data = urlopen(url, timeout=60).read()
    digest = hashlib.sha256(data).hexdigest()
    records = data.decode('ascii').splitlines()
    if len(records) != COUNTS[n] or len(set(records)) != len(records):
        raise ValueError('catalog length or record uniqueness check failed')
    rows = []
    for index, record in enumerate(records, 1):
        graph = decode_graph6(record)
        if len(graph) != n or not connected(graph) or any(len(adj) != 3 for adj in graph):
            raise ValueError(f'invalid catalog graph {n}/{index}')
        optimum = len(solve(graph))
        if dominating_at_most(graph, optimum) is None:
            independently_bad = independent_strict_check(graph, optimum)
            found_bad = None
            for v in range(n):
                witness = find_target(graph, optimum, forced_in=graph[v], forced_out=[v])
                if witness is not None:
                    assert valid(graph, witness) and v not in witness and graph[v] <= set(witness)
                    found_bad = (v, witness)
                    break
            assert (found_bad is None) == (independently_bad is None)
            rows.append(dict(n=n, catalog_index=index, graph6=record, optimum=optimum,
                             bad_maximum=int(found_bad is not None),
                             bad_witness=json.dumps(found_bad, separators=(',', ':'))))
            print(f'n={n} index={index} strict gap; bad={found_bad is not None}', flush=True)
        if index % 1000 == 0:
            print(f'n={n}: {index}/{len(records)} screened', flush=True)
    out = RESULTS / f'domination_census_n{n}.csv'
    with out.open('w', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=['n', 'catalog_index', 'graph6', 'optimum',
                                               'bad_maximum', 'bad_witness'])
        writer.writeheader()
        writer.writerows(rows)
    metadata = dict(source=url, sha256=digest, records=len(records),
                    strict_gap=len(rows), bad_maximum=sum(r['bad_maximum'] for r in rows))
    (RESULTS / f'domination_census_n{n}.json').write_text(
        json.dumps(metadata, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(metadata), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('orders', type=int, choices=sorted(COUNTS), nargs='+')
    args = parser.parse_args()
    for order in args.orders:
        run(order)
