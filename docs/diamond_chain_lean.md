# Lean verification of the diamond-chain result

## What is checked

`lean/DiamondCore.lean` defines the 18-vertex core by explicit neighbor lists,
represents a selection by an 18-bit natural number, and checks all 262,144
selections. For every admissible core selection it proves that its size is at
most 11 and, when its size is 11, at least two non-boundary core vertices are
bad. The finite computation uses Lean `native_decide`.

`lean/DiamondTransfer.lean` defines a tile by four selection bits, gives the
local selected-neighbor equations for the core and a list of tiles, and
proves `DiamondChainTransfer.exact_encoded_chain` for every k >= 0. For this
encoding the theorem states the upper bound 11+3k, provides a regular
selection attaining it, and shows every attaining selection has at least two
bad core vertices. It proves the core admissibility condition from its local
degree equations and the tile bound from a central vertex's degree equation.
The construction of an attaining selection is also checked in Lean.

Run `python lean/check.py` with the pinned toolchain (and `LEAN_EXE` set if
Lean is not on PATH). The checker compiles these modules along with the older
H(k) development. `DiamondAudit.lean` emits a separate numeric adjacency
description of the diamond chain; its directed edges agree with Python for
k=0,...,5. `DiamondCoreAudit.lean` also emits the four maximum core selections
and their bad vertices for comparison with the Python-generated artifact.
These comparisons are finite tests, not all-k equivalence proofs.
`python audit_diamond_encoding.py` additionally compares a Python spelling of
the local equations with the Python graph's selected-vertex degree test for
every subset at k=0 and k=1, and fixed-seed samples at k=2,...,5. This is a
cross-check of the intended interpretation, not a Lean equivalence proof.

## Trust and scope

The compiled Lean theorem is an all-k statement about the **local equation
encoding**. The repository does not yet contain a machine-checked proof that
`chainRegular` and `badCount` are equivalent, for every k, to the graph-level
definitions of induced degree and bad vertices for `diamondNeighbors` or the
Python graph, nor a Lean proof that that graph is connected, cubic, simple and
has the asserted vertex enumeration. These correspondences are described in
the mathematical proof and checked on finite instances, but should not be
presented as a completed graph-level formalization.

Lean reports `Lean.ofReduceBool` in the core-dependent theorems because
`native_decide` uses compiled evaluation. This relies on the correctness of
Lean's compiler in addition to the kernel and standard axioms. The earlier
H(k) formalization remains separate and does not use `native_decide`.
The independent Python checks support the finite core result but share the
same edge transcription and do not remove the compiler trust boundary.
Originality and full literature coverage are unverified.
