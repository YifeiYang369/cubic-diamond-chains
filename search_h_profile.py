"""Search each vertex for an optimal H(k) set containing all its neighbours."""
import csv,json
from pathlib import Path
from axiom.families import h_graph
from axiom.solver import valid
from axiom.target_search import find_target

def main():
    rows=[]
    for k in range(1,11):
        g=h_graph(k); n=len(g); target=n//2+2
        found=[]
        for v in range(n):
            s=find_target(g,target,forced_in=g[v],forced_out=[v])
            if s is not None:
                assert len(s)==target and valid(g,s) and v not in s and g[v]<=set(s)
                found.append((v,s))
        rows.append(dict(k=k,n=n,target=target,vertices_checked=n,violating_vertices=len(found),witness=json.dumps(found[0] if found else None,separators=(',',':'))))
        print(f'H({k}): checked {n} vertices, violations {len(found)}',flush=True)
    with Path('results/h_profile_search.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
if __name__=='__main__': main()
