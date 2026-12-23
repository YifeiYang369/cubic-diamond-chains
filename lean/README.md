# Lean verification: current scope

The project pins Lean 4.8.0 in `lean-toolchain`. After installing the [official Lean toolchain manager](https://lean-lang.org/install/manual/), run from this directory:

```text
lean Axiom.lean
lean Layer.lean
```

No mathlib or other project dependency is needed. The file contains no `sorry` or custom axioms. `#print axioms` reports Lean's standard `propext`, `Classical.choice`, and `Quot.sound` dependencies, including those used by `omega`.

The checked theorems encode the 14 Boolean membership variables for the last three strand vertices and the 11 tail vertices as natural numbers constrained to 0 or 1. Given the explicit local degree constraints and the P/Q/R interface assumptions from the cited paper, Lean checks that eight tail positions cannot be bad and that the other three imply ψ + τ ≤ 9. It combines the 11 cases into `bad_tail_bound`, and proves a conditional global arithmetic implication `conditional_family_bound` assuming the prefix inequality and that the bad vertex is in the tail. It also proves the general telescoping lemma from the local inequalities by induction on n.

**Not yet formalized:** the graph H(k), the construction and its lower bound, the published P/Q/R lemmas, derivation of the local constraints from graph adjacency, exclusion of bad vertices in the prefix, or the implication from maximum sets to the tail case. Therefore this is not a Lean proof of the all-k graph theorem. See `../docs/self_audit.md` and `../docs/h_family_hand_proof.md` for the assumptions and remaining work.


`Layer.lean` now proves the initial cap state, each local P/Q/R transition and potential inequality directly from 0/1 and local degree constraints, excludes bad vertices in an abstract cap and in each abstract layer, and propagates state and no-bad facts through arbitrary finite or infinite linked chains by induction. The finite-chain theorem only assumes conditions through the relevant layer; it has not yet been connected in Lean to a finite H(k) graph or its endpoints. These results reuse Lean standard axioms but no custom axioms or `sorry`.
