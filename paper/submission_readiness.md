# Submission readiness review

Reviewed on 23 December 2026. Candidate venue: Discrete Mathematics, with a
short Note as a possible article type. The publisher's journal-specific guide
could not be accessed in this review, so its complete current requirements and
available article types must be checked in the submission interface. This is
an internal technical review, not a journal decision or independent referee
report.

## Checks completed

* A draft PDF and its LaTeX source exist, with an English abstract, explicit
  graph, result, computer-assisted argument and references. The paper is
  explicitly marked as a working draft and is not a final submission version.
* On this review date `python paper/check_core.py` checked all 63,004 subsets
  of size at least 11 and found precisely the four listed maxima. The enhanced
  `python audit_research_note.py` checked the LaTeX edge list against the
  separate note, graph6 encoding and Lean core, and checked the LaTeX table
  against the note and the enumerated core maxima. The rendered PDF still
  needs visual inspection; no all-k equivalence of Python and Lean is proved.
  The 23 project tests passed.
* Lean 4.8.0 is present; the full `lean/check.py` run on the same date was
  recorded in `paper/README.md`. The present review checked its version but
  did not rerun the full Lean compilation. The finite core depends on
  `Lean.ofReduceBool` through `native_decide`; this is disclosed in the draft.
* A private `referee_materials.zip` contains source, proof, data and code.
  Its integrity was checked, and the standalone core check, manuscript audit,
  and full Lean checker ran successfully from an extracted copy on 23 December
  2026. The archive has not been made accessible to the journal or referees.
* Focused prior-work comparison has not identified the complete statement in
  the sources reviewed. It does not establish originality or journal-level
  significance. See `docs/research_note_review.md`.

## Items to resolve before a truthful submission

1. **Author's intellectual contribution and approval.** The author must
   personally evaluate the mathematical argument, verify the citations and
   code, edit the manuscript, and decide whether it represents their authentic
   research contribution. Only the author can approve the final submission.
2. **Disclosure.** The current disclosure is explicitly provisional. The
   [Elsevier AI policy](https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals)
   requires a manuscript-preparation declaration describing the tools, purpose
   and author oversight, and a reproducible description of AI used in research
   methods, including version and developer where applicable. Record the
   actual available tool/version history; do not invent details or assert
   human review has happened. The current draft does not yet document that
   history or completed author review.
3. **Supporting materials.** The proof depends on a finite computation.
   Determine the chosen journal's supported submission and
   access mechanism. The existing GitHub repository is private, so its URL
   alone does not guarantee referee access. Publisher policy allows that data
   may be requested for editorial review; public availability is not assumed
   mandatory without checking the specific journal's policy.
4. **Submission information and final files.** The author supplied the email
   and University of Toronto affiliation now shown in the draft, and stated
   that this work had not been submitted elsewhere or publicly published.
   The author also reported no funding and no competing interests. Other
   declarations remain subject to the journal's requirements. Finalize the PDF, the
   data/code availability statement and article type against the live author
   guide; remove working-draft instructions only after their issues are
   resolved. Do not submit elsewhere simultaneously unless venue rules allow it.

## Outcome

The result and draft are developed enough for serious submission preparation,
but the current files should not be represented as a submission-ready final
paper. None of the checks proves novelty or predicts editorial acceptance.
No journal submission or public release was made in this review.
