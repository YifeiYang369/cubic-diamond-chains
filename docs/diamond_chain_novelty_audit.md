# Prior-work and originality audit

Checked on 23 December 2026 using searches for induced 2-regular subgraphs,
induced cycle vertex number, cubic graphs, diamond insertion, and outside
vertices with three neighbors in a maximum set. This is a targeted review,
not a comprehensive review of all indexed, unpublished, or differently
phrased work. It cannot certify priority or originality.

## Closest sources

* Henning, Joos, Löwenstein and Sasse, [Induced Cycles in Graphs](https://arxiv.org/pdf/1406.0606),
  Section 4.2, Claim A, use deletion/insertion of a diamond in the study of
  induced 2-regular sets and show a lower-bound construction adding three
  selected vertices in their setting. Their paper also states the exact
  3n/4 value for diamond necklaces. Therefore neither diamond insertion nor
  the general idea of extending a selected set by three should be claimed as
  new. The cited passage alone does not establish this project's exact
  upper bound or the two-bad-vertices assertion for the specified F_k.
* Erveš and Tepeh, [Induced cycles vertex number and (1,2)-domination in
  cubic graphs](https://doi.org/10.1016/j.amc.2025.129700), Theorem 2,
  establish c_ind <= 3n/4 and characterize equality. Our family has
  c_ind=(3n-10)/4, strictly below equality, so the equality characterization
  alone does not give its exact value.
* Knor, Sedlar and Škrekovski, [Counterexamples to two conjectures on
  (1,2)-domination in cubic graphs](https://arxiv.org/html/2608.17851),
  construct H(k) and discuss a census of domination-gap graphs. The base
  graph used here is selected from an independent cubic-graph catalog; no
  attribution of its exact labeling to a particular paper figure is claimed.
  Their H(j) has 16+4j vertices, whereas F_k has 18+4k vertices, so no H(j)
  is isomorphic to any F_k. This comparison does not exclude equivalence to
  other families or a consequence of a more general result.
* Radić, Radić and Tepeh, [Structural aspects of 1-limited domination in
  cubic graphs](https://arxiv.org/html/2610.26259), study related parameters
  and graph families. No equivalence to the specific F_k statement was
  established in this targeted check.
* Henning, Joos, Löwenstein and Rautenbach, [Induced 2-Regular Subgraphs in
  k-Chordal Cubic Graphs](https://arxiv.org/abs/1406.2438), give bounds for
  cubic graphs subject to chordality and independence assumptions. The
  abstract's general lower bounds do not by themselves establish this exact
  family-specific optimum or its universal bad-vertex property. The present
  check has not ruled out an implication of other results in that paper.
* Radić and Tepeh, [On 1-limited and (1,2)-domination in cubic
  graphs](https://arxiv.org/html/2610.01796), study domination and Goldberg
  snarks. Their abstract does not state the F_k result; no complete comparison
  of all implications is claimed.

## A general implication that limits the contribution

Let S induce a 2-regular subgraph of a cubic graph on n vertices, with
|S|=s, and let b count outside vertices with three neighbors in S. Each
selected vertex has exactly one edge to the complement. Counting these cut
edges from the outside gives s <= 2(n-s)+b, so b >= 3s-2n. This is an
elementary consequence of the same cut counting used for the known 3n/4
upper bound; no novelty is claimed.

For F_k, n=18+4k and s=11+3k, so this bound gives b >= k-3. In particular,
for every k>=5, at least two bad vertices follow from the **exact value**
and general counting alone. Thus the all-k two-bad-vertex result should not
be presented as a wholly independent asymptotic phenomenon. The values
k=0,...,4 and the all-k exact optimum still need their stated proof; whether
they are already covered elsewhere remains unresolved.

## Assessment

The graph-level Lean theorem verifies the mathematical statement for the
explicit graph model, subject to the compiler trust boundary of `native_decide`.
The review located close precedents and a generic implication but did not
establish a published theorem identical to the complete statement. That is
not sufficient to assert that the statement or its proof is original. A
broader specialist literature review, checking equivalent graph families and
possible implications of existing results, is needed before making a
publication or priority claim.

## Publication readiness

The explicit graph theorem and its computer-assisted proof are a basis for a
research note, not evidence on their own of novelty, significance, or journal
acceptance. Before public release, prepare a self-contained manuscript with
the graph construction, proof, finite certificate, software and compiler trust
boundary, and a precise comparison with prior work. Check whether the result is
already implicit in stronger results and obtain an independent mathematical
review. The two-bad-vertices claim is partly explained by the elementary bound
above. A paper's author can describe a result under a chosen descriptive name;
an eponym becomes established through usage and does not itself establish
priority or originality. No author name is asserted here without confirmation.
