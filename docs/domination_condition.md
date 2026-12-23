# Screening a domination-gap condition

For finite simple cubic G, write c(G) for the maximum induced 2-regular set
size and gamma(G) for the minimum (1,2)-dominating set size. A vertex outside
a selected set is called bad when all three neighbors are selected. Consider:

> Candidate: If G is connected and gamma(G) > c(G), then no maximum
> induced 2-regular set has a bad vertex.

This is an exploratory question, not a theorem or a claim of originality.
The H(k) theorem in this repository provides instances, subject to the model
transcription boundary. The H(k) source proves the domination gap for H(k)
and identifies additional connected examples with the gap through order 22:
[Knor, Sedlar and Škrekovski](https://arxiv.org/html/2608.17851). Those
other published examples have not yet been reconstructed and checked for
bad vertices; they are an important next test.

## Connectivity cannot simply be dropped

Let G be the disjoint union H(1) + K4. Both parameters are additive across
components: an induced 2-regular set and a (1,2)-dominating set each restrict
independently to sets of the same kind on the components. The cited paper gives
c(H(1))=12 and gamma(H(1))=13; for K4, both values equal 3. Thus c(G)=15
and gamma(G)=16. Yet a maximum set can contain three vertices of the K4
component, leaving its fourth vertex bad. This is an elementary counterexample
to the candidate if connectivity is omitted; its novelty is not claimed.
The repository's test verifies the H(1) and K4 domination values by subset
enumeration and constructs a maximum bad-vertex witness in the union.

## Fixed-seed sample

Run `python explore_domination_condition.py` to reproduce
`results/domination_condition_sample.csv`. For each n in 10, 12, 14, 16,
the script generates one labeled cubic graph for every seed 0 through 299 and
discards disconnected samples. Results, including repeated isomorphic
graphs, are:

| n | connected samples | gamma > c | gamma > c and a bad maximum |
| --- | ---: | ---: | ---: |
| 10 | 300 | 12 | 0 |
| 12 | 300 | 1 | 0 |
| 14 | 300 | 0 | 0 |
| 16 | 299 | 0 | 0 |

An exact adjacency-preserving bijection search groups the 13 strict-gap
samples into three isomorphism classes: two of order 10 (representative seeds
8 and 67) and one of order 12 (seed 153). Thus these are not 13 distinct graph
structures. The representative seed for each strict case appears in the CSV.

For all 13 sampled strict-gap cases, independent subset enumeration verifies
the maximum size, absence of a dominating set of that size, and absence of a
bad maximum set. It suffices to exclude dominating sets of size c because
adding vertices preserves (1,2)-domination. A separate test compares the
domination decision search to subset enumeration on all labeled graphs of
order 4 and selected random cubic graphs of orders 6, 8 and 10.

This is a biased labeled random sample with possible repetitions, not an
exhaustive census or a proof. There are only 13 strict-gap samples, and none
at orders 14 and 16, so those two rows give no evidence about the conditional
claim. A search of the related literature has not established novelty or
settled the candidate. The main original lower-bound conjecture remains open.
