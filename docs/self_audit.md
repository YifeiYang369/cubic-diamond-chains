# Self-audit of the H(k) proof draft

## Scope and cross-checks

The proof draft depends on the graph definition and Lemmas 12–14 in [Knor, Sedlar and Škrekovski](https://arxiv.org/html/2608.17851), including the P/Q/R state classification, the five transitions and the prefix bound. The draft's additional steps are exclusion of bad vertices in the prefix and eight tail positions, three tail cases, and the construction achieving 2k+9. The two independently coded finite-state computations agree on all 26 normalized states. Exhaustive small examples and 13 tests provide supplementary evidence, not independent human review.

The review rechecked the construction and the three tail case counts against the published adjacencies. No error was identified in this self-audit; this is not a guarantee of correctness or an originality finding. The phrase “independent verifier” refers to a separate algorithmic implementation, not independent human review: both implementations use Python and transcribe the same source.

## Lean checked portion

`lean/Axiom.lean` checks all eleven possible tail bad-vertex positions, provided the bit, local degree and P/Q/R interface assumptions hold. It proves the general telescoping arithmetic by induction and combines the abstract prefix inequality with the tail bound. No custom axioms or `sorry` are used; Lean reports standard `propext`, `Classical.choice`, and `Quot.sound` dependencies. The precise definitions and reproducible version are in `lean/README.md`.

## Remaining proof obligations

1. Define H(k) and induced 2-regular sets as Lean objects, then show that its finite cap, layers and tail satisfy the respective local constraints and linking conditions.
2. Connect the Lean-checked abstract initial state, layer transitions and telescoping bound to the finite H(k) graph and its selected vertex count.
3. Connect the Lean-checked local cap/layer exclusions and conditional finite-chain induction to the finite H(k) graph, proving that any bad vertex lies in the tail.
4. Formalize the explicit 2k+9 construction, its size, induced degrees and bad vertex; connect the already published upper optimum to the maximum-set corollary.
5. Obtain external human review and conduct a comprehensive novelty search. Existing proofs may already imply the claimed result; a useful publication may require a broader theorem.

The Lean results are conditional lemmas, not a complete formal proof of the graph theorem.


## Further Lean progress

`lean/Layer.lean` checks the cap's initial state and all five local transition cases from the bit and degree assumptions, including the potential inequality. It checks both cap-centre exclusions, three cap-strand exclusions, all three internal strand exclusions and the claw-centre exclusion. A separate induction propagates the state and no-bad property along any linked finite or infinite chain satisfying the stated local assumptions. These results do not yet establish that an arbitrary finite H(k) graph satisfies those assumptions, nor do they prove the attainable lower bound. The original graph theorem remains unverified in Lean.


## Concrete graph and bridge progress

`lean/Graph.lean` uses an explicit validity predicate and adjacency list corresponding to the published construction, and proves that its witness list is duplicate-free, has size 2k+9, coincides with its selection predicate on valid vertices, has selected degree two, and has a bad vertex. `lean/Bridge.lean` connects arbitrary selections satisfying the concrete degree condition to the abstract cap, layer and tail facts. It proves an upper bound for the explicit sum of selection bits when the encoded tail-bad condition holds.

The graph encoding has not been formally proved symmetric, simple, or equivalent to an independently specified version of Definition 5. Lean has not yet connected an arbitrary graph-theoretic bad vertex to exactly one of the local bad predicates, nor proved that the objective bit sum equals a generic finite-set cardinality. Consequently the general H(k) graph theorem remains incomplete in Lean despite these verified components.


## Subsequent formal completion

The earlier open Lean obligations above were addressed for the code-defined graph: `Completion.lean` proves complete, duplicate-free vertex enumeration, count correspondence and classification of arbitrary bad vertices; `Properties.lean` proves closure, simplicity, symmetry and cubic degree; and `General.lean` proves both exact optima and the no-bad-maximum corollary for all k ≥ 1. The earlier sections document historical stages, not the current verification status. See [formal proof and trust boundary](formal_proof.md). Identification of the Lean definition with the published H(k) remains a transcription and independent-review question; novelty and publication significance also remain open.
