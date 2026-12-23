# Generalization attempts and literature notes

For a finite simple cubic graph, call a vertex outside an induced 2-regular
set S *bad* if all three of its neighbors belong to S. Define c(G) as the
maximum size of such a set, and b(G) as the maximum size among sets with a bad
vertex, when one exists. The Lean development proves c(H(k)) = 2k+10 and
b(H(k)) = 2k+9 for the explicit model, for every k >= 1. Identification with
the published H(k) is subject to the transcription qualification in
`model_audit.md`.

## A basic obstruction to generalization

Every selected vertex has exactly one edge to the complement, so the cut has
|S| edges. Since each outside vertex has at most three incident cut edges,
|S| <= 3(n-|S|), hence c(G) <= 3n/4. This upper bound and its equality
families are treated by Erveš and Tepeh, [Induced cycles vertex number and
(1,2)-domination in cubic graphs](https://dirros.openscience.si/Dokument.php?id=35341&lang=slv).
If a set S has size exactly 3n/4, equality in the count forces **every**
outside vertex to have all three neighbors in S. This elementary consequence
is the opposite of the H(k) maximum-set property; we make no novelty claim.

The connected triangle-free cube Q3 has n=8 and c=6, so its maximum sets have
bad vertices. Moreover, excluding equality in the 3n/4 bound does not repair
the proposed generalization: the 10-vertex connected triangle-free graph in
`results/generalization_counterexamples.csv` has c=7 < 3n/4 and a maximum
set with a bad vertex. The same file includes a 12-vertex example of girth 5
with c=9. The latter meets the upper bound, so its bad vertices are explained
by the equality argument above.

Run `python explore_generalization.py` to reconstruct the examples and compare
the exact branch-and-bound optimum with independent exhaustive subset
enumeration. The script verifies the recorded witnesses, connectivity, cubic
degree and girth. The 10- and 12-vertex graphs were found in fixed-seed random
searches; the listed edges are fixed to make the artifacts independent of
future random-generator changes. These examples are not an exhaustive search
or a claim of smallest possible counterexamples.

## A limited positive extension

Let G be the disjoint union of t >= 1 explicitly modeled graphs H(k_i), each
k_i >= 1. Then c(G) = sum_i (2k_i+10) and b(G) = c(G)-1. Indeed, every
induced 2-regular set restricts to one on each component. If it has a bad
vertex, one component has a bad vertex, and its contribution is at most one
less than its component maximum. Conversely, choose a bad-vertex optimum on
one component and ordinary optima on all remaining components. Thus this is a
direct corollary of the component results, not a new connected-graph theorem;
the union argument itself has not been formalized in Lean.

## Scope of literature check

The H(k) source already proves c(H(k)) = 2k+10; this project does not claim
that value as a new discovery. The distinct bad-vertex refinement is proved
for the explicit Lean graph, but an online search of the H(k) paper and related
work is not a comprehensive novelty review. Related sources include the
[H(k) preprint](https://arxiv.org/html/2608.17851), the Erveš–Tepeh article
above, and [Structural aspects of 1-limited domination in cubic graphs](https://arxiv.org/abs/2610.26259).
The searches did not establish whether the refinement is already published or
follows immediately from known results. No claim is made to have settled the
general c(G) >= n/2 conjecture.
