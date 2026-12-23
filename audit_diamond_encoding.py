"""Compare the local degree equations with graph adjacency on finite cases."""
import random

from axiom.diamond_chain import chain_graph, core

CORE = core()


def encoded_regular(k, mask):
    """Independent Python spelling of the local conditions in DiamondTransfer."""
    selected = lambda v: (mask >> v) & 1
    for v in range(18):
        if selected(v):
            degree = sum(selected(u) for u in CORE[v])
            if v == 0:
                degree += selected(2 if k == 0 else 18)
            elif v == 2:
                degree += selected(0 if k == 0 else 18 + 4*(k-1) + 3)
            if degree != 2:
                return False
    for i in range(k):
        a = 18 + 4*i
        before = 0 if i == 0 else 18 + 4*(i-1) + 3
        after = 2 if i+1 == k else 18 + 4*(i+1)
        neighbors = [(a+1,a+2,before), (a,a+2,a+3),
                     (a,a+1,a+3), (a+1,a+2,after)]
        for j in range(4):
            if selected(a+j) and sum(selected(u) for u in neighbors[j]) != 2:
                return False
    return True


def graph_regular(graph, mask):
    return all(sum((mask >> u) & 1 for u in graph[v]) == 2
               for v in range(len(graph)) if mask >> v & 1)


def audit(k, masks):
    graph = chain_graph(k)
    total = 0
    for mask in masks:
        assert 0 <= mask < 1 << len(graph)
        assert encoded_regular(k, mask) == graph_regular(graph, mask), (k, mask)
        total += 1
    return total


def main():
    print(f'k=0: {audit(0, range(1 << 18))} subsets, exhaustive', flush=True)
    print(f'k=1: {audit(1, range(1 << 22))} subsets, exhaustive', flush=True)
    for k in range(2, 6):
        rng = random.Random(1000 + k)
        masks = [rng.getrandbits(18+4*k) for _ in range(2000)]
        print(f'k={k}: {audit(k, masks)} fixed-seed samples', flush=True)


if __name__ == '__main__':
    main()
