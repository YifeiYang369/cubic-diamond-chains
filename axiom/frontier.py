"""Max-plus frontier dynamic program for induced 2-regular sets.

A state records, for every processed vertex with unprocessed neighbours,
(selection bit, number of selected neighbours already processed), and whether
an outside vertex with three selected neighbours has been fully processed.
"""
def frontier_dp(adj, capture=()):
    n=len(adj); frontier=[]; table={((),False):0}; snapshots={}
    for v in range(n):
        old=frontier; active=old+[v]
        frontier=[u for u in active if any(w>v for w in adj[u])]
        closed=[u for u in active if u not in frontier]
        updated={}
        for (state,bad),score in table.items():
            previous=dict(zip(old,state))
            for selected in (0,1):
                info={u:[bit,count] for u,(bit,count) in previous.items()}
                info[v]=[selected,sum(previous[u][0] for u in old if u in adj[v])]
                for u in old:
                    if u in adj[v]: info[u][1]+=selected
                if any(info[u][0] and info[u][1]!=2 for u in closed): continue
                new_bad=bad or any(not info[u][0] and info[u][1]==3 for u in closed)
                key=(tuple(tuple(info[u]) for u in frontier),new_bad)
                updated[key]=max(updated.get(key,-1),score+selected)
        table=updated
        if v in capture: snapshots[v]=(tuple(frontier),dict(table))
    return table,snapshots
