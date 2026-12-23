"""Independent blockwise verifier from the published H(k) construction.

This implementation does not use axiom.families or axiom.frontier. It enumerates
whole caps and layers rather than processing a graph vertex by vertex.
"""
from itertools import product
import json
from pathlib import Path

BITS3=list(product((0,1),repeat=3))
def keep(table,key,value):
    if key not in table or value>table[key]: table[key]=value

def cap_a():
    table={}
    for a1,a2 in product((0,1),repeat=2):
        for u in BITS3:
            deg=sum(u)
            if (a1 or a2) and deg!=2: continue
            bad=bool((not a1 or not a2) and deg==3)
            state=tuple((x,a1+a2) for x in u)
            keep(table,(state,bad),a1+a2+sum(u))
    return table

def layer(table):
    result={}
    for (state,bad),score in table.items():
        for nxt in BITS3:
            old_degree=[state[j][1]+nxt[j] for j in range(3)]
            if any(state[j][0] and old_degree[j]!=2 for j in range(3)): continue
            previous_bad=any(not state[j][0] and old_degree[j]==3 for j in range(3))
            for m in (0,1):
                md=sum(nxt)
                if m and md!=2: continue
                new_bad=bad or previous_bad or (not m and md==3)
                new_state=tuple((nxt[j],state[j][0]+m) for j in range(3))
                keep(result,(new_state,bool(new_bad)),score+sum(nxt)+m)
    return result

def finish(table):
    # Junction vertices U1,U2,U3,V1,V2,V3, cap B vertices Z1,Z2,Z3,B1,B2.
    # Edges follow Definition 5, encoded independently of the graph constructor.
    edges=[(0,1),(0,3),(1,3),(2,4),(2,5),(4,5),
           (3,6),(4,7),(5,8)] + [(b,z) for b in (9,10) for z in (6,7,8)]
    out={}
    for (state,bad),score in table.items():
        for tail in product((0,1),repeat=11):
            last_degree=[state[j][1]+tail[j] for j in range(3)]
            if any(state[j][0] and last_degree[j]!=2 for j in range(3)): continue
            bad_last=any(not state[j][0] and last_degree[j]==3 for j in range(3))
            degree=[0]*11
            for a,b in edges:
                degree[a]+=tail[b];degree[b]+=tail[a]
            for j in range(3): degree[j]+=state[j][0]
            if any(tail[j] and degree[j]!=2 for j in range(11)): continue
            bad_tail=any(not tail[j] and degree[j]==3 for j in range(11))
            flag=bool(bad or bad_last or bad_tail)
            keep(out,flag,score+sum(tail))
    return out

def main():
    table=cap_a(); snapshots={}; ends={}
    for k in range(1,5):
        table=layer(table)
        if k in (2,3): snapshots[k]={key:value-2*k for key,value in table.items()}
        ends[k]=finish(table)
        assert ends[k]=={False:2*k+10,True:2*k+9},(k,ends[k])
    assert len(snapshots[2])==26 and snapshots[2]==snapshots[3]
    existing=json.loads(Path('results/h_frontier_certificate.json').read_text(encoding='utf-8'))
    states={(tuple(tuple(pair) for pair in row['frontier']),row['bad']):row['score_minus_2k'] for row in existing['states']}
    assert snapshots[2]==states
    print('Independent block verifier: 26 states agree; fixed point and terminal checks k=1..4 pass.')
    print('Caveat: both implementations transcribe the same published construction.')
if __name__=='__main__': main()
