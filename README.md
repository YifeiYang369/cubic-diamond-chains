# Diamond-Chain Extensions of Cubic Cores

This project studies maximum induced 2-regular subgraphs of finite, simple, undirected cubic graphs. A vertex set S is feasible when every vertex has degree exactly 2 in G[S]. Thus G[S] may be a disjoint union of induced cycles; the empty set is also allowed. The maximum size of such a set is denoted by c_ind(G).

Henning et al. conjectured that **c_ind(G) ≥ n/2** for every simple cubic graph of order n. The conjecture does not require connectedness, bridgelessness, or planarity. A proof for connected graphs would extend to disconnected graphs by applying it to each component. This project does not prove the conjecture.

## Literature review (2026-12-23)

- [Henning et al., Induced Cycles in Graphs](https://arxiv.org/abs/1406.0606): their general lower bound for r-regular graphs gives n/4 + 1/2 when r = 3; a stronger bound holds for claw-free cubic graphs.
- [Erveš and Tepeh, Induced cycles vertex number and (1,2)-domination in cubic graphs](https://www.sciencedirect.com/science/article/pii/S0096300325004266): states the n/2 conjecture and studies its relationship with domination.
- [Knor, Sedlar and Škrekovski (2026)](https://arxiv.org/html/2608.17851): disproves two distinct conjectures involving (1,2)-domination, and explicitly notes that these counterexamples do not refute the original lower-bound conjecture. The paper reports an exhaustive search of connected cubic graphs through n = 22.
- [Radić, Radić and Tepeh (2026)](https://arxiv.org/html/2610.26259): studies a related domination parameter and notes that NP-completeness of the corresponding decision problem on cubic graphs follows from an earlier result.

This is a focused literature review, not a guarantee that every recent preprint has been found. The repository claims neither priority nor a new theorem. The key answer in the original conversation was preserved only as an inaccessible reference, so the project uses the conjecture as stated in the literature.

## Running the project

Python 3.10 or later is required; there are no third-party dependencies. From the repository root:

```text
python -m unittest discover -s tests -v
python run_experiment.py
python exhaustive_small.py
python structured_experiment.py
python explore_domination.py
python profile_h_family.py
python search_h_profile.py
python verify_h_recurrence.py
python verify_h_independent.py
```

The random experiment writes `results/random_cubic.csv` and `results/environment.json`. Each CSV row includes the complete edge set, seed, connectivity, exact optimum, and a vertex-set witness. A Boolean field records whether the result was independently checked by brute force.

For each n = 8, 10, 12, 14, 16, and 18, the experiment uses seeds 0–9. It shuffles three stubs per vertex, pairs them, and rejects loops and parallel edges. It does not filter for connectivity or remove duplicate or isomorphic graphs. Conditional on acceptance, labelled simple graphs are sampled uniformly, but isomorphism classes are not. Reusing seeds across different orders does not imply independent samples. Complete edge sets are recorded so the instances remain available even if random generation changes across Python versions.

The exact solver branches on vertex selection. It prunes when a selected vertex already has more than two selected neighbours or cannot reach two with its remaining unknown neighbours, and uses the number of remaining vertices as an objective bound. After all unpruned branches are explored, it returns an optimum. Optimality depends on the implementation; no external formal proof certificate is produced. The independent checker enumerates vertex subsets in descending order of size without using these pruning rules. Both methods share the graph representation and runtime environment.

## Round one: random samples

All 60 sampled graphs satisfied the conjectured bound. The smallest observed c_ind(G)/n was 0.6. These are exact optima for randomly selected instances, not an exhaustive search over cubic graphs or isomorphism classes, and they do not establish the bound for larger or other graphs. All 30 experimental instances with n ≤ 12 were also checked by independent subset enumeration. Running time grows exponentially; no solver timeout or external proof certificate is provided. Existing published work covers connected graphs through n = 22 and is substantially broader than this sample.

## Round two: exhaustive small labelled graphs

`exhaustive_small.py` produces `results/exhaustive_cubic_n8.csv`. It completes the lowest-numbered unfinished vertex by enumerating its possible higher-numbered neighbours. Every generated graph is checked against the independent subset enumerator, and every returned witness is validated.

| Vertices | Labelled cubic graphs | Result |
| --- | ---: | --- |
| 4 | 1 | All satisfy the bound |
| 6 | 70 | All satisfy the bound |
| 8 | 19,355 | All satisfy the bound |

The total is 19,426 labelled graphs; different labellings of isomorphic graphs are counted separately. Among the 8-vertex graphs, 35 are disconnected and consist of two copies of K4; of the connected graphs, 5,880 have optimum 5 and 13,440 have optimum 6. This finite enumeration is not a general proof and does not extend the published coverage of connected graphs.

The tests also compare the two solvers on every simple graph with at most five vertices and check the cube, Petersen graph, and small generator counts. Counts and structural tests are cross-checks, not a formal proof of program correctness.

## Next steps

Reproduce published connected-graph datasets and verify their generation coverage; add known extremal families and examples with bridges, short cycles, and high girth; explore independently verifiable integer-programming or SAT certificates; and preserve complete instances and cross-checks for any anomalies. Conduct a fresh systematic literature review and independent assessment before considering publication.

## Round three: published structured benchmarks

`structured_experiment.py` constructs two previously studied connected cubic families and writes complete edge lists, witnesses and exact results to `results/structured.csv`:

- Diamond necklaces N_k for 2 ≤ k ≤ 6, as defined in [Henning et al., Section 4.1, Observation 8](https://arxiv.org/pdf/1406.0606). The published formula c_ind(N_k) = 3k agrees with all five computations.
- H(k) for k = 1, 2, from [Knor, Sedlar and Škrekovski, Definition 5](https://arxiv.org/html/2608.17851). Their theorem gives c_ind(H(k)) = n/2 + 2; the computations return 12 and 14 respectively. These graphs are known counterexamples to two different domination conjectures, not to the n/2 conjecture. This experiment does not compute domination numbers.

All seven instances have validated witnesses, and those of order at most 20 were also checked by the independent subset enumerator. The 24-vertex instances were checked against the published exact formula, not independently brute-forced. These are benchmark reproductions, not new results. The implementation of each family is a transcription of its published definition and remains subject to transcription error; explicit edge lists are stored for inspection.

## Round four: maximum sets and domination

`explore_domination.py` exhaustively enumerates vertex subsets on H(1), N_3, and ten fixed-seed random 12-vertex cubic graphs. It records the number of maximum induced 2-regular sets, how many dominate the graph, the (1,2)-domination number, an attaining witness, complete edge lists, and profiles of maximum sets in `results/domination_exploration.csv`. The c_ind optimum used to select maximum sets comes from the branch solver; independently enumerating all subsets confirms the number of sets of that size, but the enumeration does not separately test larger sizes. H(1)'s optimum is also independently checked in the test suite. The domination number is obtained by exhaustive subset enumeration, not by the branch solver.

For H(1), the computation finds c_ind = 12, gamma_1,2 = 13, and 26 maximum induced 2-regular sets, none of which dominates. This parameter inequality is already proved in [Knor et al.](https://arxiv.org/html/2608.17851); the count and profiles are computational observations here, not a claim of novelty. In the ten sampled random graphs and N_3, every maximum set is dominating. This small sample cannot justify a general conjecture; H(1) already disproves the unrestricted claim.

For any induced 2-regular set S in a cubic graph, let x_j count vertices outside S with j neighbours in S. Counting cut edges yields the elementary identity 2|S| − n = −x_0 + x_2 + 2x_3. In H(1), the 26 maximum sets have profiles (x_0,x_1,x_2,x_3) = (1,2,5,0) for 24 sets and (2,0,6,0) for 2 sets. In particular, these instances have no outside vertex with three neighbours in a maximum set. This is an observation about one labelled graph, not a theorem about the H(k) family or a claim of an original discovery. A next research question is whether this feature persists for H(k), and if so whether it follows from the existing proof or yields a useful structural characterization. Checking larger instances requires an algorithm that counts or excludes all optimum solutions, not just one witness.

### A candidate structural question

For H(k), the published theorem gives c_ind = n/2 + 2. Our computations suggest the following **candidate property**: every maximum induced 2-regular set S in H(k) has x_3 = 0 (no outside vertex has all three neighbours in S). Its originality is unknown; the existing paper's state-based proof may already imply it. It concerns a special known family, not all cubic graphs, and would not by itself establish the general n/2 conjecture.

`profile_h_family.py` enumerates all subsets of the published optimal size for k = 1, 2, 3; it finds respectively 26, 62, and 122 maximum sets, all with x_3 = 0. Detailed profiles are in `results/h_family_profiles.csv`. `search_h_profile.py` uses a separate constrained feasibility search for k = 1 through 10: for each outside vertex it forces all three neighbours into a set of the published optimum size, and searches exhaustively for a feasible set. No such set was found in these instances; results are in `results/h_profile_search.csv`. The constrained search has been checked against exhaustive enumeration on all simple graphs of order four and against H(1). Its negative results are implementation-dependent and have no independently checkable formal certificates. The optimum size is taken from the published theorem, not proved by this search.

A useful next step is a rigorous proof or disproof for arbitrary k, starting from the published P/Q/R interface states and checking every possible tail configuration. A subsequent finite-state certificate is presented below; independent verification and originality review remain open.

## Round five: a finite-state certificate

A max-plus frontier calculation yields a computer-assisted argument for all k ≥ 1: in H(k), the largest induced 2-regular set containing a bad outside vertex has size 2k + 9, one less than the published maximum 2k + 10. Thus no maximum set has a bad outside vertex. The finite transition certificate, induction, assumptions, and limitations are described in [the proof note](docs/h_family_certificate.md); `verify_h_recurrence.py` produces the 26-state table in `results/h_frontier_certificate.json`.

This is a candidate mathematical result, not yet independently reviewed or established as original. The graph family and its maximum size are known. The claim depends on the fidelity of the graph transcription and the finite-state implementation, which is tested but not formally verified. It does not prove the general conjecture.

A separate blockwise verifier (`verify_h_independent.py`) independently enumerates the cap, each claw layer and the tail, and agrees with every normalized state and terminal check. It does not import the graph constructor or vertex-at-a-time dynamic program. Both transcribe the same published construction; independent human review and a full originality audit remain necessary.

## Round six: a case-based proof draft

[The case-based note](docs/h_family_hand_proof.md) derives the same family-specific bound from the original paper's P/Q/R lemmas. It reduces all possible bad vertices to three tail positions, establishes the bound in each case and gives an explicit attaining set for every k ≥ 1. This is a draft for independent mathematical review; it depends on the published lemmas, and its originality or value beyond that paper has not been established. The explicit construction is tested for k = 1 through 10, while the argument in the note is intended for all k.

## Round seven: self-audit and partial Lean verification

The [self-audit](docs/self_audit.md) separates the published assumptions, checked tail cases, construction and remaining obligations. `lean/Axiom.lean`, pinned to Lean 4.8.0, proves all 11 tail cases and a general telescoping lemma under explicit hypotheses. The graph, prefix exclusion and attaining construction are not yet formalized, so this is not a complete Lean verification of the all-k theorem. See [Lean instructions](lean/README.md).

## Round eight: Lean checks for the layered prefix

`lean/Layer.lean` proves the local initial-state and P/Q/R transition rules, their potential inequality, and local bad-vertex exclusions from explicit 0/1 and degree hypotheses. It also proves propagation along a linked finite or infinite abstract chain. These are conditional results and are not yet connected to the finite H(k) graph; the full graph theorem and explicit construction remain to be formalized. See the updated [audit](docs/self_audit.md).

## Round nine: concrete adjacency and Lean bridges

`lean/Graph.lean` defines concrete vertices and adjacency lists and checks an explicit 2k+9 witness, including distinctness and selected degrees. `lean/Bridge.lean` derives the local cap, layer and tail conditions from this representation, proves the prefix potential bound and the tail-bad upper bound for a sum of selection bits. The representation's equivalence to the published graph, the generic bad-vertex classification and bit-sum/cardinality correspondence remain open formal obligations. Run `python lean/check.py` with the pinned Lean toolchain; see [verification scope](lean/README.md).

## Round ten: formal theorem in the concrete Lean model

Lean now proves for every k ≥ 1 that the explicit graph in `lean/Graph.lean` has induced 2-regular optimum 2k+10 and bad-constrained optimum 2k+9, with constructions attaining both values. The development also proves vertex enumeration and graph symmetry, simplicity and cubic degree. See [the formal statement and trust boundary](docs/formal_proof.md), and run `python lean/check.py` using the pinned Lean toolchain. Earlier README sections describe historical intermediate stages; this section states the current verification scope.

The model transcribes the published graph definition; its all-k identification with the published H(k) has not been formally compared to an independent formal specification. Lean and Python edge sets agree for k=1,...,5. Originality and independent human review remain open.

## Generalization audit (December 2026)

See [the H(k) model audit](docs/model_audit.md) and [generalization and
literature notes](docs/generalization_and_literature.md). A 10-vertex connected
triangle-free cubic graph has a maximum induced 2-regular set with a bad
vertex even though its optimum is strictly below 3n/4. Reproduce the recorded
examples and independent small-instance verification with
`python explore_generalization.py`; the graph edges and witnesses are in
`results/generalization_counterexamples.csv`. These are examples from fixed
seeds, not an exhaustive census. The literature search does not establish
novelty of the H(k) refinement.

The [domination-gap exploration](docs/domination_condition.md) records a
connected counterexample refuting the previously proposed condition, a
correction to an earlier search error, and independently checked fixed-seed
samples.

Catalog-wide screening through order 18 and its provenance are described in
the same note. The explicit counterexample can also be checked independently
with `python verify_connected_counterexample.py`.

An [infinite connected diamond-chain family](docs/diamond_chain_theorem.md)
has a computer-assisted proof of c_ind=11+3k and at least two bad vertices
outside every maximum set. The [Lean verification](docs/diamond_chain_lean.md)
now checks the all-k theorem for an explicit graph adjacency model, with a
native-computation trust boundary. [Prior-work audit](docs/diamond_chain_novelty_audit.md)
explains known related results and why originality remains unverified.
An English [working research note](docs/diamond_chain_research_note.md) gives
the complete construction, computer-assisted proof and limitations; it is
not a priority claim or a public release.
