# Author review guide

The author, Yifei Yang, is the only person who can judge whether this draft
represents their intellectual contribution, verify its reasoning and sources,
and approve its final submission. This guide supports that review; it does
not certify that it has occurred. The draft was developed with substantive AI
assistance and must not be submitted with inaccurate statements about the
author's review, contribution, or the AI's role.

## The research question and its limits

An induced 2-regular vertex set is one in which every selected vertex has
exactly two selected neighbors. It can contain several separate cycles. The
paper defines a particular graph F_k for every nonnegative integer k, proves
its maximum set size is 11+3k, and proves that each maximum set has two
outside vertices all of whose three neighbors are selected. It does not
resolve the general cubic-graph conjecture. A focused literature search found
closely related techniques, but did not establish that this full statement is
new or mathematically significant enough for a given journal.

## Check the proof in four steps

1. Draw the 18-vertex edge list in the paper, remove edge 0--2, and confirm
   the resulting connected core has degree two at 0 and 2 and degree three
   everywhere else. Check how the diamonds are joined, including k=0.
2. Check why restricting any induced 2-regular set to the core gives an
   admissible core set: only the two boundary vertices can gain a neighbor
   outside the core. Verify that the computational lemma covers all possible
   admissible core subsets and bounds their size by 11.
3. Check that at most three vertices can be selected in each diamond, then
   inspect T_0 and the chosen three-vertex triangle in each diamond to see
   that the upper bound is attained for every k.
4. For a maximum set, equality forces the core part to have size 11. The
   four-row table provides at least two bad non-boundary core vertices for
   every admissible core maximum. Their neighbors are unchanged when the chain
   is attached, so they remain bad in F_k. Independently check the cut-edge
   count in the final section and its consequence for k>=5.

## Verify the computational part

Run `python paper/check_core.py` with Python 3.10 or later. It examines every
subset of size at least 11, checks the 11-vertex table, and checks T_0. Read
the script and compare its edge list to the paper before relying on it. Run
`python audit_research_note.py` from the complete repository to cross-check
the LaTeX edge list, graph6, Lean core and table in the separate note. The
paper's table should also be compared to the note and program output by eye.

The full Lean verification uses Lean 4.8.0 and `python lean/check.py`. The
graph-level theorem is in `lean/DiamondBridge.lean`; the finite check uses
`native_decide`, relying on the compiler in addition to the kernel. The Lean
and Python constructions are compared only for k=0,...,5. Lean proves the
claim for its own explicit graph definition for all k; the transcription
from prose has not been proved equivalent for all k.

## Check cited sources and disclosure

Read the cited sources, especially Claim A in Henning et al. and Theorem 2 in
Erveš and Tepeh. Confirm the manuscript does not present known diamond
insertion as new and understand that these comparisons do not rule out other
previous results. The assistant used OpenAI Codex to explore arguments,
inspect literature, write and check code, and draft text. The precise model
and version history across prior sessions is not fully documented. Complete
the AI declaration honestly after reviewing and editing the manuscript, and
check the journal's current policy. Do not assert the review is complete
until it actually is.

Finally verify the author's affiliation and email, any conflicts or funding,
whether the work is under consideration elsewhere, the availability of code
for referees, and the journal's submission rules. Approval of a journal
submission is a decision by the author, not an inference from a check script.
