"""Enumerate all sets at the published optimum size in H(k)."""
import csv,json
from collections import Counter
from itertools import combinations
from pathlib import Path
from axiom.families import h_graph
from axiom.solver import solve

def profiles_for(k):
    g=h_graph(k); n=len(g); target=n//2+2
    assert len(solve(g))==target
    masks=[sum(1<<u for u in ns) for ns in g]; profiles=Counter()
    for subset in combinations(range(n),target):
        mask=sum(1<<v for v in subset)
        if all((masks[v]&mask).bit_count()==2 for v in subset):
            profile=tuple(sum((masks[v]&mask).bit_count()==j for v in range(n) if not mask>>v&1) for j in range(4))
            assert 2*target-n == -profile[0]+profile[2]+2*profile[3]
            profiles[profile]+=1
    return profiles

def main():
    rows=[]
    for k in (1,2,3):
        profiles=profiles_for(k)
        for profile,count in sorted(profiles.items()):
            rows.append(dict(k=k,n=16+4*k,optimum=10+2*k,x0=profile[0],x1=profile[1],x2=profile[2],x3=profile[3],count=count))
        print(f'H({k}): {sum(profiles.values())} optimum sets, profiles={dict(profiles)}',flush=True)
    with Path('results/h_family_profiles.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]); w.writeheader();w.writerows(rows)
if __name__=='__main__': main()
