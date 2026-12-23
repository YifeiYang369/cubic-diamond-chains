import random

def from_edges(n, edges):
    adj=[set() for _ in range(n)]
    for u,v in edges:
        if not (0<=u<n and 0<=v<n) or u==v or v in adj[u]: raise ValueError("invalid edge")
        adj[u].add(v); adj[v].add(u)
    return adj

def random_cubic(n, seed):
    if n<4 or n%2: raise ValueError("n must be even and >= 4")
    rng=random.Random(seed)
    for _ in range(100000):
        stubs=[v for v in range(n) for _ in range(3)]; rng.shuffle(stubs)
        edges=[tuple(sorted(stubs[i:i+2])) for i in range(0,len(stubs),2)]
        if all(u!=v for u,v in edges) and len(set(edges))==len(edges): return from_edges(n,edges)
    raise RuntimeError("rejection limit reached")

def connected(adj):
    seen={0}; stack=[0]
    while stack:
        for u in adj[stack.pop()]-seen: seen.add(u); stack.append(u)
    return len(seen)==len(adj)
