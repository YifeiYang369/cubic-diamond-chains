# Domination-gap candidate: refuted

For finite simple cubic G, c(G) is the maximum induced 2-regular set size and
gamma(G) the minimum (1,2)-dominating set size. A vertex outside a selected
set is *bad* when all three neighbors are selected. We previously considered:

> If G is connected and gamma(G) > c(G), no maximum induced 2-regular set
> has a bad vertex.

**This candidate is false.** In the [House of Graphs connected cubic
catalog](https://houseofgraphs.org/Cubic), the order-18 record at index 1258
(one-based index into `cub18.g6`) is connected and cubic and has c=11 and
gamma=12. It has a maximum set S = {4,5,6,7,8,10,12,13,14,15,17} with bad
vertex 9, whose neighbors are {6,8,12}. Vertices are numbered 0 through 17
by the graph6 representation `Q}GWOGA?gB?H?C?@_?O?A??K??w`.

The independent subset enumeration in `census_domination_condition.py`
verifies c=11, rules out (1,2)-dominating sets of **every size at most 11**,
and finds a bad maximum set. A 12-vertex dominating witness is
{0,1,2,4,6,7,8,10,11,14,16,17}, proving gamma=12. This graph is among the
connected order-18 strict-gap graphs discussed in [Knor, Sedlar and
Škrekovski](https://arxiv.org/html/2608.17851); identification with any
specific drawing or labeling in that paper has not been established.
No novelty is claimed for the graph or the counterexample.

`python verify_connected_counterexample.py` independently scans all 2^18
vertex subsets with a bit-mask implementation. It finds exactly four maximum
induced 2-regular sets and all four have a bad vertex; it also finds ten
minimum (1,2)-dominating sets. The subset scan uses the same graph6 decoder,
so its numerical checks do not independently verify the catalog transcription.

## Correction to earlier results

The previous version incorrectly asserted that adding vertices preserves
(1,2)-domination. It need not: an added vertex can have only one neighbor in
the original set. Consequently, testing only dominating sets of size c did
not establish gamma > c. For example, random cubic graph n=10 seed=67 has
c=6, has a dominating set {0,1,2,3,9} of size 5, and has none of size 6.
This graph was incorrectly included in the earlier strict-gap sample.

The code now checks all sizes up to c, and independent enumeration does the
same for every retained strict-gap case. The corrected random sample has 11
strict-gap records at n=10 and 1 at n=12, representing one isomorphism class
at each order; n=14 and n=16 have none. All 12 lack bad maximum sets. The
sample consists of 300 generated labeled graphs per order, excluding one
disconnected n=16 graph; it is not a census.

The previously proved Lean statement for the explicit H(k) graph does not
depend on this erroneous domination search. As before, the connection to the
published H(k) is subject to the graph transcription boundary.

## Catalog-wide screening

`python census_domination_condition.py 10 12 14 16 18` downloads the connected
cubic graph6 catalogs from House of Graphs and screens every record. It checks
record counts, graph6 validity, simple cubic degree, connectivity and unique
encoded records. It records the source URL and SHA-256 for each downloaded
file; it does not itself prove that the catalog is complete or non-isomorphic.

| Vertices | Catalog records | gamma > c | Strict-gap graphs with a bad maximum |
| --- | ---: | ---: | ---: |
| 10 | 19 | 1 | 0 |
| 12 | 85 | 1 | 0 |
| 14 | 509 | 1 | 0 |
| 16 | 4,060 | 1 | 0 |
| 18 | 41,301 | 4 | 1 |

Each strict-gap case is independently checked by enumerating subsets to
verify c, exclude dominating sets of all sizes <= c, and check whether a bad
maximum exists. Results for every such case, including catalog index and
graph6 record, are saved in `results/domination_census_n*.csv`; metadata and
file hashes are in the corresponding JSON files. The other records were
screened by the branch-and-bound and domination searches; their correctness,
and the catalog's completeness, remain assumptions for the overall census.
The separate explicit 18-vertex counterexample is supported by exhaustive
subset verification and does not depend on the catalog being complete.

## Disconnected example

Even without the connected counterexample above, the disjoint union H(1)+K4
is a counterexample: the parameters are additive across components, the
published H(1) values are c=12 and gamma=13, and both values are 3 for K4.
Selecting three vertices of the K4 component in a maximum set leaves its
fourth vertex bad. This observation is a direct consequence of the component
values; no novelty is claimed.
