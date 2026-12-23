# Lean verification

## Reproduce

The project pins Lean 4.8.0 in `lean-toolchain`. Install the [official Lean toolchain manager](https://lean-lang.org/install/manual/) and Python 3.10 or later. From this directory run:

```text
python check.py
```

No mathlib or other Lean project dependency is required. If the Lean executable is not on PATH, set `LEAN_EXE` to its absolute path. The checker compiles each module into a temporary directory, checks the proofs, and compares Lean's directed edge lists with the independent Python graph constructor for k = 1,...,5. The latter is a finite transcription check, not an all-k proof of correspondence to a paper.

## Theorem checked

In `General.lean`, `AxiomGeneral.exact_maximum_and_bad_gap` proves, for every natural k ≥ 1, all four statements for the graph defined in `Graph.lean`:

1. Every induced 2-regular selection has at most 2k+10 vertices.
2. A selection with 2k+10 vertices exists.
3. Every induced 2-regular selection with a bad vertex has at most 2k+9 vertices.
4. A selection with a bad vertex and 2k+9 vertices exists.

`AxiomGeneral.maximum_has_no_bad` gives the stated corollary. A bad vertex is a valid unselected vertex all three of whose neighbours are selected. The quantification is over Boolean selections; `Completion.lean` proves the vertex enumeration is complete and duplicate-free and that its filtered length equals the sum used in the proof. `Properties.lean` proves neighbour closure, symmetry, absence of loops and repeated neighbours, and degree three, for valid vertices and k ≥ 1. Thus the result is a graph theorem for this explicit Lean model.

## Model and trust boundary

The model directly transcribes Definition 5 of [Knor, Sedlar and Škrekovski](https://arxiv.org/html/2608.17851). Lean uses zero-based indices: `a 0, a 1` correspond to a₁,a₂; `u j i` to u⁽ʲ⁺¹⁾ᵢ; `m i` to mᵢ; `p j` to u⁽ʲ⁺¹⁾ₖ₊₁; and `v j`, `z j`, `b j` to their one-based names in the paper. Inspect `Graph.lean` for the complete adjacency specification. Lean proves the theorem for that definition; identifying this definition with the natural-language published graph requires external review. Agreement with the Python graph at five sizes gives additional evidence only.

There is no `sorry`, `admit`, custom axiom, mathlib dependency, or `native_decide` in these modules. `#print axioms` reports Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The proof does not import the paper's P/Q/R lemmas as axioms: the local state transition, induction, upper bounds, and attaining constructions are proved in Lean. The programming-language compiler, Lean kernel, standard axioms, code transcription and theorem statement remain part of the trust boundary. The exact bad-vertex result is a candidate contribution; its novelty and mathematical significance remain unverified, and independent human review is required.

## Modules

- `Axiom.lean`: local tail constraints and bounds.
- `Layer.lean`: initial cap, transitions, potential inequality and no-bad induction.
- `Graph.lean`: explicit graph and 2k+9 construction.
- `Bridge.lean`: local facts derived from concrete adjacency and prefix bound.
- `Completion.lean`: complete vertex list, counting, arbitrary-bad classification and exact bad-constrained optimum.
- `Properties.lean`: graph structural properties.
- `General.lean`: unrestricted optimum and final corollary.
- `GraphAudit.lean`: finite edge export for cross-checking.

## Diamond-chain graph theorem

`DiamondBridge.lean` proves `DiamondGraphBridge.complete_diamond_chain_theorem`
for all k >= 0, directly for the adjacency function `diamondNeighbors`. It
establishes the vertex count, distinct in-range neighbors, no loops, symmetry,
connectedness, optimum 11+3k with an attaining selection, and two distinct
bad vertices for every maximum selection. Its finite core proof in
`DiamondCore.lean` uses `native_decide`, so this newer theorem depends on
`Lean.ofReduceBool` and Lean's compiler in addition to the standard axioms.
The earlier H(k) theorem described above does not use `native_decide`.

`DiamondAudit.lean` and `DiamondCoreAudit.lean` support finite cross-checks
against Python; see [the trust boundary](../docs/diamond_chain_lean.md) and
[the targeted originality audit](../docs/diamond_chain_novelty_audit.md).
