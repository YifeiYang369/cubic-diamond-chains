# Reproducibility materials

The manuscript is `paper/diamond_chain.pdf`; its editable source is
`paper/diamond_chain.tex`. `paper/check_core.py` is a standalone Python 3.10+
enumeration of every core subset of size at least 11. From the archive root:

```
python paper/check_core.py
python audit_research_note.py
```

The second command also uses the Markdown research note, Lean core and graph6
encoding to cross-check the LaTeX edge list and table against the note. These
are finite transcription checks; inspect the compiled PDF independently.

The Lean sources are pinned by `lean/lean-toolchain` to Lean 4.8.0. With this
Lean version on PATH (or `LEAN_EXE` set to its path), run:

```
python lean/check.py
```

The checker verifies Lean modules and compares graph encodings at finitely
many sizes. The diamond-chain finite core check uses `native_decide`, which
relies on Lean's compiler as well as the kernel and standard axioms. The
entire Lean/Python graph equivalence for all k is not formally proved. The
prior-work and trust-boundary notes under `docs` provide additional context.
