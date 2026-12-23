"""Exact branch-and-bound for maximum induced 2-regular vertex set."""
def solve(adj):
    n=len(adj)
    if any(v in ns or any(u<0 or u>=n or v not in adj[u] for u in ns) for v,ns in enumerate(adj)):
        raise ValueError("expected a simple undirected graph with vertices 0..n-1")
    best=[]
    state=[-1]*n
    def search(i, count):
        nonlocal best
        if count+n-i<=len(best): return
        for v in range(i):
            if state[v]==1:
                chosen=sum(state[u]==1 for u in adj[v])
                unknown=sum(state[u]==-1 for u in adj[v])
                if chosen>2 or chosen+unknown<2: return
        if i==n:
            best=[v for v in range(n) if state[v]==1]; return
        state[i]=1; search(i+1,count+1)
        state[i]=0; search(i+1,count)
        state[i]=-1
    search(0,0)
    return best

def valid(adj, selected):
    s=set(selected)
    return len(s)==len(selected) and all(0<=v<len(adj) and len(adj[v]&s)==2 for v in s)
