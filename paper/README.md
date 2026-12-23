# Submission preparation (private working files)

`diamond_chain.tex` is an English draft by Yifei Yang; `diamond_chain.pdf` is
its rendered version. `check_core.py` independently enumerates the 63,004
subsets of size at least 11 for the graph encoded in that script. Run it with
Python 3.10 or later. It is a convenient supplement and does not itself
verify transcription from the paper: use the repository's
`audit_research_note.py` and review the edge list as well.

On 23 December 2026, Lean 4.8.0 was downloaded from the official Lean GitHub
release and `python lean/check.py` completed successfully on Windows. The
checker reports `Lean.ofReduceBool` among the dependencies of the
diamond-chain graph theorem because the finite verification uses
`native_decide`. The check compared the Lean and Python diamond-chain graphs
at k=0,...,5, not for all k. The local Lean binaries are outside this repo.

## Candidate journal

[Discrete Mathematics](https://www.sciencedirect.com/journal/discrete-mathematics)
covers graph theory and publishes short research Notes. Its current journal
page lists a no-publication-fee subscription option and a separately priced
open-access option; check the current terms before deciding. It seeks
significant original research. Whether this particular result meets the
editorial bar is uncertain. The candidate is a recommendation, not an
assertion that the paper is ready or will be accepted.

Before submission, the author must personally check the proof and code,
assess the limited originality review, review and edit the text, supply an
accurate contact email and affiliation or independent-researcher status,
select an article type and verify the current
[author guide](https://www.sciencedirect.com/journal/discrete-mathematics/publish/guide-for-authors)
and [publisher AI policy](https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals).
The manuscript contains a draft AI disclosure and must accurately describe
the research and code assistance, including details required in the methods
section. Do not represent author review as completed until it has happened.
Decide how to provide the computational materials to referees; the GitHub
repository is private, and no public release is implied by this draft.

An alternative, [DMTCS](https://dmtcs.episciences.org/en/for-authors),
welcomes self-contained short notes, but requires deposit of the paper on
arXiv or HAL before journal submission. It is therefore not the default for
the user's preference to keep the work private until a publication decision.

The draft has not been submitted to any journal or deposited on a preprint
server by this workflow. Originality and research significance are not yet
established. An independent specialist review would provide additional
evidence, but this document does not claim such a review has occurred.
