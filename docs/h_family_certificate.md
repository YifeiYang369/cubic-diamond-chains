# A frontier certificate for a structural property of H(k)

## Claim and scope

Let H(k), k ≥ 1, be the graph in Definition 5 of [Knor, Sedlar and Škrekovski](https://arxiv.org/html/2608.17851), constructed by `axiom.families.h_graph`. Call a vertex **bad** for a vertex set S if it is outside S and all three of its neighbours lie in S. A finite-state computation gives

- the largest induced 2-regular set with no bad vertex has size 2k + 10;
- the largest induced 2-regular set with at least one bad vertex has size 2k + 9.

Consequently no maximum induced 2-regular set in H(k) has a bad vertex. The first value reproduces the published optimum. The second value and its corollary are candidate new observations; originality and independent mathematical review are outstanding. They apply only to this graph family. This is a computer-assisted proof conditional on correctness of the graph transcription, recurrence and finite certificate, not a formally verified proof.

## Finite-state argument

Process vertices in the order used in `h_graph`: the first K2,3 cap (five vertices), the k claw layers (four vertices each), and the eleven-vertex junction and second cap. At any point the frontier consists of processed vertices with at least one unprocessed neighbour. For each frontier vertex store its selection bit and the number of already processed neighbours selected. Also store a Boolean flag saying whether a bad vertex has already left the frontier. For each state retain the greatest number of selected processed vertices that can yield that state.

When processing vertex v, try both selection bits. Increase the stored counts of its processed neighbours and set its own count from their bits. A vertex leaves the frontier exactly after its last neighbour has been processed; at that point its count is final. Reject the state if a selected departing vertex has count other than two; otherwise set the flag if an unselected departing vertex has count three. The score increases by the selection bit. Merging equal states by taking the largest score is valid because future choices and constraints depend only on the frontier and the flag. By induction over vertices, the table gives exact maxima for every state. At the end, the frontier is empty, so its two Boolean entries are the desired maxima.

After each complete claw layer the frontier consists exactly of the three strand vertices. Each further claw layer has the same edges to the previous frontier and to its own four vertices, and therefore induces the same max-plus transition F on the state table; this remains true before the final junction. The all-k step is a finite fixed-point check: after subtracting 2i from every score at the end of layer i, the complete tables at layers 2 and 3 agree, including all reachable states and the Boolean flag. They have 26 states. Because F is unchanged and commutes with adding a constant to all scores, the equality implies by induction that the normalized table is identical after every layer i ≥ 2. The final junction and cap have the same incidence with the three frontier vertices for every k, so the terminal transfer is also fixed and translation-equivariant. The terminal calculation at k = 2 therefore gives 2k + 10 and 2k + 9 for every k ≥ 2. The separately computed k = 1 terminal table gives 12 and 11.

## How to audit

Run `python verify_h_recurrence.py`. It constructs H(4), checks exact equality of the complete normalized 26-state tables after layers 2 and 3, and independently computes the two terminal entries for k = 1, 2, 3, 4. It writes all 26 normalized entries to `results/h_frontier_certificate.json`. The proof above explains why these finite checks cover every k, rather than extrapolating from a numerical pattern. The tests compare the frontier algorithm against direct enumeration on every simple graph of at most five vertices, including both flag values. Separate subset enumeration checks H(1)–H(3) maximum-set profiles. These checks reduce but do not eliminate transcription or implementation risk; a second independently implemented verifier or formalization is an appropriate next step.


## Independent blockwise cross-check

Run `python verify_h_independent.py`. This second verifier uses the published cap, four-vertex claw layer and eleven-vertex tail directly; it neither imports the graph constructor nor the vertex-at-a-time frontier implementation. It enumerates each entire block, derives its boundary transition, and checks equality with every entry of the original 26-state certificate as well as the k = 1, 2, 3, 4 terminal values. The automated test also compares the complete intermediate tables after layers 1–4. The checks are algorithmically distinct but both transcribe the same mathematical construction and both use Python; they are not an independent human or formal proof.

## Relationship to prior work

The published paper's Lemmas 12–15 and Theorem 16 give the P/Q/R transitions, tail bounds and c_ind(H(k)) = 2k + 10. A targeted review of that paper found no explicit statement of the bad-vertex optimum 2k + 9 or its corollary. This is not evidence of priority: its existing case analysis may imply the result, and this focused check is not a comprehensive literature search. The next step is a hand-checkable argument from its equality cases, followed by an independent mathematical and literature review.
