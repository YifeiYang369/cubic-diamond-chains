# Lean verification: current scope

The project pins Lean 4.8.0 in `lean-toolchain`. After installing the [official Lean toolchain manager](https://lean-lang.org/install/manual/), run from this directory:

```text
python check.py
```

No mathlib or other project dependency is needed. The file contains no `sorry` or custom axioms. `#print axioms` reports Lean's standard `propext`, `Classical.choice`, and `Quot.sound` dependencies, including those used by `omega`.

The checked theorems encode the 14 Boolean membership variables for the last three strand vertices and the 11 tail vertices as natural numbers constrained to 0 or 1. Given the explicit local degree constraints and the P/Q/R interface assumptions from the cited paper, Lean checks that eight tail positions cannot be bad and that the other three imply ψ + τ ≤ 9. It combines the 11 cases into `bad_tail_bound`, and proves a conditional global arithmetic implication `conditional_family_bound` assuming the prefix inequality and that the bad vertex is in the tail. It also proves the general telescoping lemma from the local inequalities by induction on n.

**Not yet formalized:** a proof that the concrete adjacency representation is a finite simple undirected graph identical to the published H(k), the identification of the sum of arbitrary selection bits with set cardinality, and the conversion of a general bad-vertex statement into the local bad-cap/layer/tail predicates. The full all-k graph theorem is not yet a Lean theorem. See `../docs/self_audit.md` and `../docs/h_family_hand_proof.md`.


`Layer.lean` now proves the initial cap state, each local P/Q/R transition and potential inequality directly from 0/1 and local degree constraints, excludes bad vertices in an abstract cap and in each abstract layer, and propagates state and no-bad facts through arbitrary finite or infinite linked chains by induction. The finite-chain theorem only assumes conditions through the relevant layer; it has not yet been connected in Lean to a finite H(k) graph or its endpoints. These results reuse Lean standard axioms but no custom axioms or `sorry`.


`Graph.lean` defines a concrete finite-validity predicate, vertex types, an adjacency list, the selected-set predicate and an explicit witness list. Lean proves the witness list has no repeated vertices, has length 2k+9, is exactly the valid vertices satisfying the selection predicate, has induced selected degree 2 at each of its vertices, and has the designated bad vertex. These properties are relative to the adjacency-list definition; symmetry, absence of duplicate neighbours, exact equivalence to the paper's H(k), and abstract graph-library integration have not been proved.

`Bridge.lean` derives the cap, internal-layer and tail constraints directly from the concrete adjacency list and the hypothesis that selected vertices have degree 2. It proves the cap and internal layers cannot contain a bad vertex in their explicit Boolean encodings, constructs the tail interface and prefix-potential bound by induction, and derives the numerical upper bound when `BadTail` holds. The objective is an explicit sum of membership bits; equivalence to the size of an arbitrary vertex subset and exhaustive classification of a generic bad vertex are still to be formalized. No theorem should yet be described as a complete proof for the published graph family.

If Lean is installed outside PATH, set `LEAN_EXE` to its absolute executable path before running `python check.py`. The checker builds temporary `.olean` files outside the repository and deletes them on exit.
