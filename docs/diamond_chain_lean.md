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

`lean/DiamondBridge.lean` connects those constraints to the explicit
`diamondNeighbors` adjacency list for **every** chain length. Its theorem
`DiamondGraphBridge.complete_diamond_chain_theorem` proves that the numeric
vertex list has 18+4k distinct entries; neighborhoods contain three distinct
in-range vertices and no self-loop; adjacency is symmetric; every pair of
vertices is connected by a path; every induced 2-regular selection has size
at most 11+3k; a selection attaining that value exists; and every attaining
selection has two distinct bad vertices. It quantifies over arbitrary Boolean
selection functions on the numeric vertices. The count is the length of the
filtered complete vertex list, and badness uses the actual adjacency list.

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

The graph-level theorem concerns the explicit Lean definition
`diamondNeighbors`. Its correspondence to the separate Python construction is
checked for k=0,...,5, but is not proved in Lean for every k. Both descriptions
are transcriptions of the construction in the project notes; the theorem is
about the Lean graph regardless of the Python implementation. A reviewer
should inspect the statement and construction, particularly the graph encoding.

Lean reports `Lean.ofReduceBool` in the core-dependent theorems because
`native_decide` uses compiled evaluation. This relies on the correctness of
Lean's compiler in addition to the kernel and standard axioms. The earlier
H(k) formalization remains separate and does not use `native_decide`.
The independent Python checks support the finite core result but share the
same edge transcription and do not remove the compiler trust boundary.
Originality and full literature coverage are unverified; see
`diamond_chain_novelty_audit.md` for prior work and a general bound that already
implies part of the bad-vertex conclusion for sufficiently large k.
