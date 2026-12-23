# Audit of the H(k) transcription

This is a manual, category-by-category comparison of the Lean model in
`lean/Graph.lean` with Definition 5 of Knor, Sedlar and Škrekovski,
[Counterexamples to two conjectures on (1,2)-domination in cubic graphs](https://arxiv.org/html/2608.17851).
It is an audit, not a machine-checked isomorphism to an independently formalized
version of the paper. Throughout, k >= 1 and j = 1, 2, 3.

| Paper | Lean vertex | Range |
| --- | --- | --- |
| a_j | `a (j-1)` | j = 1, 2 |
| u_i^j | `u (j-1) i` | 0 <= i <= k |
| m_i | `m i` | 1 <= i <= k |
| u_(k+1)^j | `p (j-1)` | j = 1, 2, 3 |
| v_j, z_j | `v (j-1)`, `z (j-1)` | j = 1, 2, 3 |
| b_j | `b (j-1)` | j = 1, 2 |

The lists below specify undirected edges; the Lean neighbor function lists
each endpoint's neighbors. There are no further edge categories in the paper.

| Paper edge category | Lean neighbor clauses checked |
| --- | --- |
| a_1, a_2 joined to all u_0^j | `a` and `u` at i = 0 |
| u_(i-1)^j--u_i^j and m_i--u_i^j for 1 <= i <= k | `u` and `m`; boundary i = 0 and i = k checked separately |
| u_k^j--u_(k+1)^j | `u` at i = k and `p` |
| triangle u_(k+1)^1, u_(k+1)^2, v_1 | `p 0`, `p 1`, `v 0` |
| triangle u_(k+1)^3, v_2, v_3 | `p 2`, `v 1`, `v 2` |
| v_j--z_j | `v` and `z` |
| every z_j joined to b_1 and b_2 | `z` and `b` |

The vertex count is 2 + 3(k+1) + k + 3 + 3 + 3 + 2 = 4k+16,
as in the source. The Lean development separately proves closure, symmetry,
absence of loops and degree 3, and proves the list of vertices is complete and
without repetitions. It also proves the optimization statements for this
explicit model. `lean/check.py` compares its edges with the Python model for
k = 1,...,5; this finite check is not an all-k isomorphism proof, and the two
implementations could share a transcription mistake. No mismatch was found in
this manual comparison. An independent review or a second formalization of
Definition 5 would strengthen confidence in the connection to the paper.
