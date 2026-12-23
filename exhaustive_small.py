"""Enumerate all labelled simple cubic graphs through n=8, with brute cross-check."""
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path
from axiom.graphs import from_edges, connected
from axiom.solver import solve, valid
from axiom.bruteforce import brute

def cubic_graphs(n):
    # Complete the least vertex with remaining degree; each edge set appears once.
    degree=[3]*n
    edges=[]
    def generate():
        v=next((i for i,d in enumerate(degree) if d),None)
        if v is None:
            yield from_edges(n,edges); return
        candidates=[u for u in range(v+1,n) if degree[u]>0]
        need=degree[v]
        if need>len(candidates): return
        degree[v]=0
        for subset in combinations(candidates,need):
            for u in subset: degree[u]-=1; edges.append((v,u))
            yield from generate()
            for u in reversed(subset): degree[u]+=1; edges.pop()
        degree[v]=need
    yield from generate()

def main():
    results=[]
    for n,expected in ((4,1),(6,70),(8,19355)):
        histogram=Counter()
        for g in cubic_graphs(n):
            witness=solve(g); other=brute(g)
            if not valid(g,witness) or len(witness)!=len(other):
                raise AssertionError((n,g,witness,other))
            histogram[(connected(g),len(witness))]+=1
        count=sum(histogram.values())
        if count!=expected: raise AssertionError((n,count,expected))
        for (conn,optimum),total in sorted(histogram.items()):
            results.append(dict(n=n,connected=conn,optimum=optimum,count=total,meets_half=2*optimum>=n))
        print(f"n={n}: {count} labelled graphs, all independently checked",flush=True)
    with Path('results/exhaustive_cubic_n8.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=results[0]); w.writeheader(); w.writerows(results)
if __name__=='__main__': main()
