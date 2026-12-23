"""Enumerate induced 2-regular sets and (1,2)-dominating sets independently."""
import csv,json
from collections import Counter
from itertools import combinations
from pathlib import Path
from axiom.families import h_graph,diamond_necklace
from axiom.graphs import random_cubic
from axiom.solver import solve

def analyze(g):
    n=len(g); masks=[sum(1<<u for u in ns) for ns in g]; full=(1<<n)-1
    optimum=len(solve(g)); best_count=dominating_best=0; gamma=None; gamma_witness=None; profiles=Counter()
    # Enumerate all subsets once; degrees are computed independently of branch solver.
    for mask in range(1<<n):
        size=mask.bit_count()
        if size!=optimum and gamma is not None and size>=gamma: continue
        selected=[v for v in range(n) if mask>>v&1]
        if any((masks[v]&mask).bit_count()<2 for v in selected): continue
        outside=full^mask
        dominates=all(masks[v]&mask for v in range(n) if outside>>v&1)
        if size==optimum and all((masks[v]&mask).bit_count()==2 for v in selected):
            best_count+=1; dominating_best+=int(dominates)
            profile=tuple(sum((masks[v]&mask).bit_count()==j for v in range(n) if outside>>v&1) for j in range(4))
            assert 2*size-n==-profile[0]+profile[2]+2*profile[3]
            profiles[profile]+=1
        if dominates and (gamma is None or size<gamma): gamma=size; gamma_witness=selected
    return optimum,best_count,dominating_best,gamma,gamma_witness,profiles

def main():
    cases=[('H',1,h_graph(1)),('diamond_necklace',3,diamond_necklace(3))]
    cases += [('random_n12_seed',seed,random_cubic(12,seed)) for seed in range(10)]
    rows=[]
    for family,parameter,g in cases:
        optimum,count,dom,gamma,witness,profiles=analyze(g)
        rows.append(dict(family=family,parameter=parameter,n=len(g),optimum=optimum,maximum_sets=count,dominating_maximum_sets=dom,gamma_12=gamma,profiles=json.dumps({','.join(map(str,p)):v for p,v in sorted(profiles.items())},separators=(',',':')),domination_witness=json.dumps(witness,separators=(',',':')),edges=json.dumps([[v,u] for v in range(len(g)) for u in sorted(g[v]) if v<u],separators=(',',':'))))
        print(f'{family} {parameter}: c={optimum}, gamma={gamma}, max sets={count}, dominating max sets={dom}',flush=True)
    with Path('results/domination_exploration.csv').open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
if __name__=='__main__': main()
