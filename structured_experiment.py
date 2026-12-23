"""Reproduce published c_ind values for selected structured cubic graphs."""
import csv,json
from pathlib import Path
from axiom.families import diamond_necklace,h_graph
from axiom.graphs import connected
from axiom.solver import solve,valid
from axiom.bruteforce import brute

def main():
    rows=[]
    cases=[('diamond_necklace',k,diamond_necklace(k),3*k) for k in range(2,7)]
    cases += [('H',k,h_graph(k),2*k+10) for k in (1,2)]
    for family,k,g,expected in cases:
        n=len(g); assert all(len(adj)==3 for adj in g) and connected(g)
        s=solve(g); assert valid(g,s) and len(s)==expected
        checked=n<=20
        if checked: assert len(brute(g))==len(s)
        rows.append(dict(family=family,k=k,n=n,expected=expected,optimum=len(s),brute_checked=checked,witness=json.dumps(s,separators=(',',':')),edges=json.dumps([[v,u] for v in range(n) for u in sorted(g[v]) if v<u],separators=(',',':'))))
        print(f'{family} k={k} n={n} optimum={len(s)} brute_checked={checked}',flush=True)
    with Path('results/structured.csv').open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]); w.writeheader(); w.writerows(rows)
if __name__=='__main__': main()
