"""Explicit benchmark families; see README for source definitions."""
from axiom.graphs import from_edges

def diamond_necklace(k):
    if k < 2: raise ValueError("k must be at least 2")
    edges=[]
    for i in range(k):
        a,b,c,d=(4*i+j for j in range(4))
        edges.extend([(a,c),(a,d),(b,c),(b,d),(c,d),(a,4*((i+1)%k)+1)])
    return from_edges(4*k,edges)

def h_graph(k):
    if k < 1: raise ValueError("k must be at least 1")
    names=['a1','a2']+[f'u{j}_0' for j in range(1,4)]
    for i in range(1,k+1): names += [f'u{j}_{i}' for j in range(1,4)]+[f'm{i}']
    names += [f'u{j}_{k+1}' for j in range(1,4)]+['v1','v2','v3','z1','z2','z3','b1','b2']
    index={name:i for i,name in enumerate(names)}; edges=[]
    def add(a,b): edges.append((index[a],index[b]))
    for a in ('a1','a2'):
        for j in range(1,4): add(a,f'u{j}_0')
    for i in range(1,k+1):
        for j in range(1,4): add(f'u{j}_{i-1}',f'u{j}_{i}'); add(f'm{i}',f'u{j}_{i}')
    for j in range(1,4): add(f'u{j}_{k}',f'u{j}_{k+1}')
    u1,u2,u3=(f'u{j}_{k+1}' for j in range(1,4))
    for a,b in [(u1,u2),(u1,'v1'),(u2,'v1'),(u3,'v2'),(u3,'v3'),('v2','v3')]: add(a,b)
    for j in range(1,4):
        add(f'v{j}',f'z{j}')
        for b in ('b1','b2'): add(b,f'z{j}')
    return from_edges(len(names),edges)
