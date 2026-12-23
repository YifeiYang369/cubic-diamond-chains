import csv, json, platform
from pathlib import Path
from axiom.graphs import random_cubic, connected
from axiom.solver import solve, valid
from axiom.bruteforce import brute

def main():
    rows=[]
    for n in (8,10,12,14,16,18):
        for seed in range(10):
            g=random_cubic(n,seed); solution=solve(g)
            assert valid(g,solution)
            if n<=12: assert len(solution)==len(brute(g))
            rows.append(dict(n=n,seed=seed,connected=connected(g),edges=json.dumps([[v,u] for v in range(n) for u in sorted(g[v]) if v<u],separators=(',',':')), optimum=len(solution),witness=json.dumps(solution,separators=(',',':')),ratio=len(solution)/n,meets_half=2*len(solution)>=n,brute_checked=n<=12))
    path=Path('results/random_cubic.csv'); path.parent.mkdir(exist_ok=True)
    with path.open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]); w.writeheader(); w.writerows(rows)
    Path('results/environment.json').write_text(json.dumps({'python':platform.python_version(),'implementation':platform.python_implementation(),'platform':platform.platform(),'generator':'configuration model rejection, random.Random(seed)','samples_per_n':10},indent=2)+'\n',encoding='utf-8')
    print('samples:',len(rows),'minimum ratio:',min(r['ratio'] for r in rows),'violations:',sum(not r['meets_half'] for r in rows))
if __name__=='__main__': main()
