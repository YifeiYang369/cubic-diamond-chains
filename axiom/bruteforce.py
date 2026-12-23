"""Independent subset enumeration, for small graphs only."""
from itertools import combinations

def brute(adj):
    n=len(adj)
    for size in range(n,-1,-1):
        for subset in combinations(range(n),size):
            if all(sum(u in subset for u in adj[v])==2 for v in subset):
                return list(subset)
