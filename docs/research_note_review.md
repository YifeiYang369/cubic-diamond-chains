# Literature comparison and internal proof review

Review date: 23 December 2026. This is an internal review by the same AI
assistant involved in producing the project, not an independent expert review.
It does not certify originality, priority, or publication readiness.

## Literature comparison

Searches combined `induced 2-regular`, `induced cycle number`, `induced cycles
vertex number`, `cubic`, `diamond`, `chain`, `insertion`, `replacement`, and
`exact`. Results and sources were inspected selectively; this is not an
exhaustive citation search, nor a proof that no equivalent result exists.

* [Henning et al., Induced Cycles in Graphs, Section 4.2, Claim A](https://arxiv.org/pdf/1406.0606),
  show that a 2-regular selection can be extended by three vertices when a
  diamond is inserted in the situation considered there. This gives a lower
  bound, not the upper bound used in this note. Their main structural theorem
  there concerns claw-free cubic graphs; F_k contains the induced claw with
  center 4 and leaves 2, 5, 6, for every k. This class distinction does not
  rule out other results or consequences.
* [Erveš and Tepeh, Theorem 2](https://dirros.openscience.si/Dokument.php?id=35341&lang=eng#page=3)
  give c_ind(G) <= 3n/4 and characterize equality. For n=18+4k the integer
  upper bound is 13+3k, two larger than this note's 11+3k. The cited theorem
  alone therefore does not imply the exact value.
* [Knor, Sedlar and Škrekovski, Definition 5](https://arxiv.org/html/2608.17851)
  define H(j) on 16+4j vertices, so no H(j) is isomorphic to F_k. Their work
  also considers other graphs; a vertex-count comparison with H(j) alone
  cannot exclude equivalence to those graphs or to other known constructions.
* [Henning et al., k-chordal cubic graphs](https://arxiv.org/abs/1406.2438)
  state lower bounds under different hypotheses. Their abstract alone does
  not give the exact value or the bad-vertex assertion; a full implication
  analysis is still needed.

No identical full statement was identified in this focused search. The
unresolved question is whether the exact upper bound or the entire statement
follows from a result expressed in different language or a more general
theorem, including work not retrieved here.

## Model and proof checks

1. `python audit_research_note.py` reads the edge list and maximum-set table
   directly from the manuscript. It checks edge count, degree, connectedness,
   the graph6 encoding, and equality with the literal core adjacency list
   in Lean. It enumerates all subsets of size at least 11 and checks the four
   rows, their bad-vertex sets, and the attaining core set. It does not rely
   on the project's Python graph definition. It shares the paper's edge list
   as input and is not an external review.
2. The all-k argument was checked case by case: when k=0, the restored edge
   supplies at most one additional neighbor to each boundary vertex; when
   k>0, each boundary has one connection to the diamond chain. Four selected
   vertices in a diamond would overfill an internal vertex; the witness uses
   a triangle in each diamond and omits both core boundaries and every d_i.
   Equality forces the core part to have size 11, so the two internal bad
   vertices listed by the finite lemma persist in the whole graph.
3. The Lean graph adjacency definition was inspected against the construction:
   core boundary attachments, four diamond positions, inter-diamond edges,
   and k=0 all have matching descriptions. The top-level theorem quantifies
   over Boolean selections and asserts the count bound, a witness, two distinct
   bad vertices, cubic neighborhoods, symmetry, and connectedness. This is a
   source-level review, not a new Lean compilation or a formal proof of
   equivalence between the prose, Python and Lean for every k.
4. The formal finite check uses `native_decide` and therefore has the recorded
   compiler trust boundary. Both original Python checks share one input edge
   list; the new check reads the independently displayed paper list but cannot
   establish that a human-intended graph or its catalog provenance is correct.

The review found no discrepancy in these checks. It does not replace a fresh
Lean run, an all-k formal equivalence proof, independent mathematical review,
or a comprehensive novelty investigation.
