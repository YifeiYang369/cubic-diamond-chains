# Project Axiom 001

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
