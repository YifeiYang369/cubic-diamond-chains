"""Diamond-chain graphs based on an explicit 18-vertex connected cubic graph."""
from axiom.graphs import from_edges

BASE_EDGES = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,5),
              (4,6),(5,7),(6,8),(6,9),(7,10),(7,11),(8,9),(8,10),
              (9,12),(10,11),(11,13),(12,13),(12,14),(13,15),
              (14,16),(14,17),(15,16),(15,17),(16,17)]
BASE_WITNESS = {4,5,6,7,8,10,12,13,14,15,16}
BOUNDARY = (0, 2)


def core():
    return from_edges(18, [e for e in BASE_EDGES if e != BOUNDARY])


def chain_graph(k):
    if k < 0:
        raise ValueError('k must be nonnegative')
    edges = [e for e in BASE_EDGES if e != BOUNDARY]
    previous = 0
    for i in range(k):
        a,b,c,d = (18 + 4*i + j for j in range(4))
        edges.extend([(previous,a),(a,b),(a,c),(b,c),(b,d),(c,d)])
        previous = d
    edges.append((previous,2))
    return from_edges(18 + 4*k, edges)


def witness(k):
    return sorted(BASE_WITNESS | {18 + 4*i + j for i in range(k) for j in range(3)})
