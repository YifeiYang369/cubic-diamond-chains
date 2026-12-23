# Self-audit of the H(k) proof draft

## Scope and cross-checks

The proof draft depends on the graph definition and Lemmas 12–14 in [Knor, Sedlar and Škrekovski](https://arxiv.org/html/2608.17851), including the P/Q/R state classification, the five transitions and the prefix bound. The draft's additional steps are exclusion of bad vertices in the prefix and eight tail positions, three tail cases, and the construction achieving 2k+9. The two independently coded finite-state computations agree on all 26 normalized states. Exhaustive small examples and 13 tests provide supplementary evidence, not independent human review.

The review rechecked the construction and the three tail case counts against the published adjacencies. No error was identified in this self-audit; this is not a guarantee of correctness or an originality finding. The phrase “independent verifier” refers to a separate algorithmic implementation, not independent human review: both implementations use Python and transcribe the same source.

## Lean checked portion

`lean/Axiom.lean` checks all eleven possible tail bad-vertex positions, provided the bit, local degree and P/Q/R interface assumptions hold. It proves the general telescoping arithmetic by induction and combines the abstract prefix inequality with the tail bound. No custom axioms or `sorry` are used; Lean reports standard `propext`, `Classical.choice`, and `Quot.sound` dependencies. The precise definitions and reproducible version are in `lean/README.md`.

## Remaining proof obligations

1. Define H(k) and induced 2-regular sets as Lean objects and show the 14 local variables satisfy the encoded tail constraints.
2. Formalize, or independently verify, the paper's prefix state and potential lemmas for all k.
3. Prove in Lean that no first-cap or claw-layer vertex can be bad, so any bad vertex lies in the tail.
4. Formalize the explicit 2k+9 construction, its size, induced degrees and bad vertex; connect the already published upper optimum to the maximum-set corollary.
5. Obtain external human review and conduct a comprehensive novelty search. Existing proofs may already imply the claimed result; a useful publication may require a broader theorem.

The Lean results are conditional lemmas, not a complete formal proof of the graph theorem.
