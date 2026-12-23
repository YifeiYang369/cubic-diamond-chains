# An exact induced-cycle number for a family of cubic diamond chains

**Yifei Yang**

*Working research note — 23 December 2026. Originality, significance, and the
presentation have not been independently reviewed. This is not a claim of
priority or a public release.*

## Abstract

We specify a family of connected simple cubic graphs F_k on 18+4k vertices,
for integers k >= 0. Using an exhaustive computation on an explicit 18-vertex
core, we prove that the largest vertex set inducing a 2-regular subgraph of
F_k has size 11+3k. Every maximum set has at least two vertices outside it
whose three neighbors all lie in the set. A Lean development verifies the
statement for an explicitly defined adjacency model; its finite core check
uses compiled evaluation. We compare the result with known diamond operations
and explain an elementary counting bound that implies part of the second
assertion. No claim is made that this family-specific statement is new.

## 1. Definitions and context

All graphs are finite and simple. For a graph G, let c_ind(G) be the maximum
cardinality of a set S for which G[S] is 2-regular. In a cubic graph, call an
outside vertex *bad for S* if all three of its neighbors belong to S.

For each k >= 0, we construct F_k from the following explicit graph B on
vertices 0,...,17, whose 27 edges are:

```text
01 02 03 12 13 24 35 45 46
57 6-8 6-9 7-10 7-11 8-9 8-10 9-12 10-11
11-13 12-13 12-14 13-15 14-16 14-17 15-16 15-17 16-17
```

Here, for example, `01` means {0,1} and `6-8` means {6,8}. Delete edge
{0,2} to obtain a core C. For each i in {0,...,k-1}, introduce four new
vertices a_i,b_i,c_i,d_i with edges a_i b_i, a_i c_i, b_i c_i, b_i d_i and
c_i d_i. If k > 0 add the edges 0 a_0, d_i a_(i+1) for 0 <= i < k-1,
and d_(k-1) 2. If k = 0 instead restore {0,2}. The result is F_k.

B is the graph encoded by `Q}GWOGA?gB?H?C?@_?O?A??K??w`, recorded as
index 1258 in the [House of Graphs connected cubic catalog](https://houseofgraphs.org/Cubic).
The explicit edge list fixes the object for this note; the graph's catalog
provenance and labeling are not claimed as new discoveries.

## 2. Result

**Theorem.** For every integer k >= 0, F_k is connected, simple and cubic,
has n=18+4k vertices, and

    c_ind(F_k) = 11+3k = (3n-10)/4.

Every S attaining this maximum has at least two distinct bad vertices.

The theorem concerns this particular family; it does not establish a general
lower bound for cubic graphs or an infinite family of counterexamples to a
domination conjecture. Its proof depends on the following finite computation.

**Finite core lemma.** Call T contained in V(C) admissible when every selected
vertex other than 0 and 2 has exactly two neighbors in T, and every selected
vertex among 0 and 2 has one or two neighbors in T. Then |T| <= 11. Exactly
four admissible sets have size 11; the following table lists all of them and
all their bad vertices outside {0,2}, using neighborhoods in C:

| T | Bad vertices |
| --- | --- |
| {0,2,3,4,5,8,9,10,11,12,13} | {1,6,7} |
| {1,2,3,4,5,8,9,10,11,12,13} | {6,7} |
| {4,5,6,7,8,10,12,13,14,15,16} | {9,11,17} |
| {4,5,6,7,8,10,12,13,14,15,17} | {9,11,16} |

In particular, each such T has at least two bad vertices. The third set,
denoted T_0, omits 0 and 2 and induces a 2-regular subgraph of C.

**Finite verification.** The following direct enumeration specifies the
check, with `N_C(v)` computed from the edge list after deleting {0,2}:

```text
maxima := empty list
for each subset T of {0,...,17}:
    if every v in T satisfies
       |N_C(v) intersect T| in ({1,2} if v in {0,2} else {2}):
        assert |T| <= 11
        if |T| = 11:
            record T and every v outside T union {0,2}
            such that N_C(v) is contained in T
assert recorded rows equal the four rows in the table
assert T_0 omits 0,2 and all its vertices have two neighbors in T_0
```

This enumerates all 2^18 subsets. The repository's bit-mask implementation
records the table and histogram; a separate combinations-based implementation
checks all 31,180 subsets of size at least 12 and all 31,824 subsets of size
11. Both use the same transcribed edge list. Thus the implementations are
independent in their enumeration methods but not in the graph input.
The separate `audit_research_note.py` reads the edge list and the table from
this note, compares the core with the literal Lean adjacency list and graph6
encoding, and checks every subset of size at least 11. This is an internal
cross-check and is not a substitute for independent mathematical review.

**Proof of the theorem, conditional on the finite core lemma.** The core C is
connected, its two boundary vertices have degree two, and all its other
vertices have degree three. Each added diamond has two degree-two endpoints
and two degree-three internal vertices. The connecting edges therefore make
F_k a connected simple cubic graph with 18+4k vertices.

Let S induce a 2-regular subgraph of F_k and set T=S intersect V(C). Every
selected non-boundary vertex has two neighbors in T. A selected boundary
vertex has at most one neighbor outside C, or across the restored edge when
k=0; hence it has one or two neighbors in T. Thus T is admissible and
|T| <= 11. At most three vertices from any diamond belong to S, because
selecting all four gives its internal vertices three selected neighbors.
Consequently |S| <= 11+3k.

Conversely, take T_0 and, in each diamond, select a_i,b_i,c_i. The unselected
boundary vertices and d_i ensure that no connecting edge adds a neighbor to
a selected vertex. The selected vertices in T_0 and each selected diamond
triangle have exactly two selected neighbors, giving a set of size 11+3k.

If S is maximum, equality in the upper bound forces |T|=11. By the table,
there are at least two bad vertices outside T and outside {0,2}. All their
neighbors are in the core and unchanged in F_k, so they are distinct bad
vertices for S. This proves the theorem. □

## 3. Comparison and limitations

Henning, Joos, Löwenstein and Sasse [1, Section 4.2, Claim A] use diamond
deletion and insertion and obtain an increase of at least three in their
setting. Neither that operation nor the idea of adding three vertices is
claimed as new here. Erveš and Tepeh [2] prove c_ind(G) <= 3n/4 for cubic
graphs and characterize equality. The value above is strictly below that
bound: after rounding, their upper bound is 13+3k, two above the value here.
Their equality characterization alone does not provide the stated exact value.
The claw-free hypothesis of the principal theorem in [1] also does not apply
to F_k: vertices 4,2,5,6 induce a claw centered at 4. The H(j) graphs of
Knor, Sedlar and Škrekovski [3] have 16+4j
vertices, so no H(j) is isomorphic to an F_k, whose order is 2 modulo 4.
This observation does not exclude equivalence to another family or an
implication of a more general theorem.

For any induced 2-regular set S in a cubic graph on n vertices, let b be the
number of bad vertices. Exactly |S| edges leave S. Every outside vertex has
at most two neighbors in S unless it is bad, so |S| <= 2(n-|S|)+b. Hence
b >= 3|S|-2n. For a maximum set in F_k this gives b >= k-3; in particular,
for k >= 5 the two-bad-vertices conclusion follows from the exact value and
this elementary counting bound. The core argument also covers k=0,...,4.

The graph-level Lean theorem is
`DiamondGraphBridge.complete_diamond_chain_theorem`, for the explicit
`diamondNeighbors` definition. The finite core result uses `native_decide`
and relies on compiled evaluation as well as the Lean kernel. The Lean and
Python graph descriptions agree for k=0,...,5; their equivalence for every k
has not been formally proved. Independent checking of the model, a broader
literature review, and an assessment of the result's significance remain
open. Details and reproducibility instructions are in `diamond_chain_lean.md`
and `diamond_chain_novelty_audit.md`.
The focused [literature and internal proof review](research_note_review.md)
records the checked implications and remaining gaps.

## References

1. M. A. Henning, F. Joos, C. Löwenstein and T. Sasse, “Induced Cycles in
   Graphs,” *Graphs and Combinatorics* 32 (2016), 2425–2441.
   [doi:10.1007/s00373-016-1713-z](https://doi.org/10.1007/s00373-016-1713-z).
   [Preprint](https://arxiv.org/abs/1406.0606).
2. R. Erveš and A. Tepeh, “Induced cycles vertex number and (1,2)-domination
   in cubic graphs,” *Applied Mathematics and Computation* 510 (2026), 129700.
   [doi:10.1016/j.amc.2025.129700](https://doi.org/10.1016/j.amc.2025.129700).
3. M. Knor, J. Sedlar and R. Škrekovski, “Counterexamples to two conjectures
   on (1,2)-domination in cubic graphs,” preprint, 2026.
   [arXiv:2608.17851](https://arxiv.org/abs/2608.17851).
