# An infinite diamond-chain family: a computer-assisted theorem

## Claim and status

The following is a proof for a concrete infinite family, with one finite
18-vertex lemma checked by two independently structured Python enumerations.
Lean also verifies the core and an all-k local-equation encoding; see
`diamond_chain_lean.md` for the remaining graph-level connection and the
compiler trust boundary. The checks share the same core edge transcription.
Novelty is not established: diamonds and induced
cycle parameters already appear in the literature. In particular this is not
a solution of the general cubic-graph lower-bound conjecture.

For every k >= 0, let F_k be the graph defined below. Then F_k is a connected
simple cubic graph on 18+4k vertices, and:

1. its maximum induced 2-regular vertex set has size **11+3k**; and
2. **every** maximum such set has at least two bad vertices, where a bad
   vertex lies outside the set and has all three neighbors in it.

Equivalently, c_ind(F_k)=(3|V(F_k)|-10)/4. These values approach the general
3n/4 upper bound, not the conjectured n/2 lower bound. The construction uses
the order-18 graph at index 1258 in the [House of Graphs connected cubic
catalog](https://houseofgraphs.org/Cubic); that graph and its domination-gap
property are not claimed as new. The related literature includes
[Erveš and Tepeh](https://doi.org/10.1016/j.amc.2025.129700) and the
[H(k) preprint](https://arxiv.org/html/2608.17851).

## Definition

Start with vertices 0,...,17 and the edges in `BASE_EDGES` in
`axiom/diamond_chain.py`. This is the graph encoded by
`Q}GWOGA?gB?H?C?@_?O?A??K??w`. Delete edge 0--2, leaving a core C with
boundary vertices 0 and 2 of degree two; all other core vertices have degree
three. For i=0,...,k-1 introduce vertices a_i,b_i,c_i,d_i and edges
a_i b_i, a_i c_i, b_i c_i, b_i d_i, c_i d_i. Join 0 to a_0, d_i to a_(i+1),
and d_(k-1) to 2. When k=0, restore edge 0--2 instead. This makes each
boundary and each diamond endpoint degree three, and the connected core stays
connected. Hence F_k is connected, simple, cubic and has 18+4k vertices.

## Finite core lemma

Call T contained in V(C) *admissible* if every selected non-boundary vertex
has exactly two neighbors in T and every selected boundary vertex has one or
two neighbors in T. Then:

* |T| <= 11.
* There are exactly four admissible sets of size 11, and each has at least
  two bad non-boundary vertices, meaning unselected core vertices of degree
  three with all neighbors in T.
* T0={4,5,6,7,8,10,12,13,14,15,16} is admissible, has size 11, omits both
  boundary vertices, and every vertex of T0 has exactly two core neighbors
  in T0. In particular, vertex 9 is bad.

`python diamond_chain_experiment.py` checks all 2^18 core subsets by bit
masks and saves the histogram and the four 11-vertex sets in
`results/diamond_chain_core_histogram.json` and
`results/diamond_chain_core_maxima.json`. `python verify_diamond_core.py`
independently loops over combinations: it checks all 31,180 subsets of size
at least 12, then all subsets of size 11, and checks the displayed witness.
Both use the same explicit edge list, so they do not independently establish
its intended provenance; the theorem itself is stated for that edge list.

## Proof from the finite lemma

Let S be any induced 2-regular vertex set of F_k, and let T=S intersect V(C).
Every selected non-boundary core vertex has exactly two neighbors in T. A
selected boundary vertex has exactly two neighbors in S and at most one
neighbor through an edge added to C. This includes the restored boundary edge
when k=0. Thus it has one or two neighbors in T within C, and T is
admissible and |T| <= 11.

At most three vertices of each diamond can belong to S: if all four were
selected, b_i and c_i would each have three selected neighbors. Consequently
|S| <= 11+3k.

For the reverse inequality, select T0 and, in every diamond, select
{a_i,b_i,c_i}, leaving d_i unselected. Since both core boundary vertices and
all d_i are unselected, each selected diamond vertex has exactly two
selected neighbors, as does every vertex of T0. This gives an induced
2-regular set of size 11+3k.

Finally, suppose S is any maximum set. Equality in the upper bound forces
|T|=11. By the finite lemma, at least two non-boundary core vertices outside
T have all three core neighbors in T. Their neighborhoods are unchanged in
F_k, so they remain bad for S. This proves both claims for all k >= 0,
conditional on the verified finite core lemma.

## What this does not establish

The 18-vertex base graph satisfies gamma_1,2 > c_ind, but this inequality does
not persist through this family: a size-c_ind dominating set exists already
at k=2. The theorem does not claim otherwise. An all-k graph-level equivalence
proof, transcription review, and a deeper search for equivalent results remain
appropriate before claiming originality or publication readiness.
