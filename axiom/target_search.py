"""Exact feasibility search for a chosen cardinality with forced vertices."""
def find_target(adj, target, forced_in=(), forced_out=()):
    n=len(adj); state=[-1]*n
    if not 0 <= target <= n: return None
    ins=set(forced_in); outs=set(forced_out)
    if ins & outs or any(v<0 or v>=n for v in ins|outs): raise ValueError('invalid forced vertices')
    for v in ins: state[v]=1
    for v in outs: state[v]=0
    def search():
        count=state.count(1); unknown=state.count(-1)
        if count>target or count+unknown<target: return None
        for v in range(n):
            if state[v]==1:
                selected=sum(state[u]==1 for u in adj[v]); undecided=sum(state[u]==-1 for u in adj[v])
                if selected>2 or selected+undecided<2: return None
        if not unknown: return [v for v in range(n) if state[v]==1]
        # Choose near already selected vertices to expose infeasibility sooner.
        v=max((v for v in range(n) if state[v]==-1),key=lambda v:sum(state[u]==1 for u in adj[v]))
        for x in (1,0):
            state[v]=x; result=search()
            if result is not None: state[v]=-1; return result
        state[v]=-1
        return None
    return search()
