# Formal theorem and audit boundary

## Checked statement

For every natural k ≥ 1, the concrete graph defined by `lean/Graph.lean` has 4k+16 vertices. The Lean theorem `AxiomGeneral.exact_maximum_and_bad_gap` proves that the maximum size of an induced 2-regular vertex set is 2k+10, and that the maximum over such sets having an outside vertex adjacent to three selected vertices is 2k+9. Both maxima have explicit attaining constructions. The corollary `AxiomGeneral.maximum_has_no_bad` proves that no maximum set has such an outside vertex.

The proof is not conditional on the source paper's state lemmas or on computational sampling. The bit-level transition, induction, graph constraints, arbitrary bad-vertex classification, count and witnesses are part of the Lean development. `AxiomComplete.all_membership` and `all_distinct` verify that the counted list enumerates all valid vertices once. `GraphProperties` verifies each valid vertex has three distinct valid neighbours, the adjacency relation is symmetric and loop-free. See `lean/README.md` for module-level details and reproducibility.

## Explicit limits

The source paper defines H(k) in [Definition 5](https://arxiv.org/html/2608.17851). The Lean construction is an explicit transcription with the indexing map documented in `lean/README.md`. The theorem applies unconditionally to the code-defined model. Its identification with the published family relies on human review of that transcription: there is no formal object in the paper to compare against. A separate Python construction gives identical directed edge sets for k=1,...,5; this is a finite cross-check, not a proof of equivalence for all k.

Lean reports standard `propext`, `Classical.choice`, and `Quot.sound`, and the development contains no `sorry`, `admit`, custom axioms or `native_decide`. This does not substitute for checking the statement, the model, the Lean toolchain, or a thorough literature review. The value 2k+10 was previously published; whether the 2k+9 bad-constrained result is new or is implicit in prior work is unresolved. No claim is made that the result settles the general cubic-graph conjecture or is ready for publication.
