# Sources, scope and checks for the twin threshold

[Statement and proof](PROOF.md) · [Cover bound](COVERS.md) · [Examples](CONSTRUCTIONS.md) · [Checker](check_twins.py)

## Source and scope

Mykhaylo Tyomkyn and Andrew J. Uzzell, [Strong Turán stability](https://doi.org/10.37236/4717), Electronic Journal of Combinatorics 22(3), P3.9 (2015), give the order of the deficit. [Problem 5.1, p. 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) asks for its sharp leading constant, in the form of the supremum of the coefficients forcing twins. The edge threshold uses a weak inequality and the logarithm has base two. The [arXiv version](https://arxiv.org/pdf/1409.8665v1#page=11) calls this Problem 3.12. Remark 5.2 in the journal gives $`1/20\le c_2\le1`$, where the preprint's Remark 3.13 gives $`1/10\le c_2\le1`$. The problem itself agrees across the two versions.

The answer here gives a deficit to within $`O_r(n)`$ for **every** fixed rank and every sufficiently large order. This settles the supremum. The estimate on its own leaves the endpoint behavior open. It also implies a lower bound on the number of vertices with twins in Question 5.3 (preprint Question 3.14), whose exact minimum is outside this claim.

The structural input is [Popielarz, Sahasrabudhe and Snyder, Theorem 1.2](https://arxiv.org/pdf/1608.04675v3#page=2). It gives a large complete multipartite subgraph, the subject of different questions in the source paper. The cost of making vertices distinguishable **outside** that subgraph is the issue here.

## Research record and credit

This proof was developed in [Cinna Davis's project](https://itsdavis.com/) with OpenAI Codex. The [December 11 handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1514#issuecomment-7635825934) by the earlier project worker contains the weighted-cover approach, sharp bounds and constructions for two and three parts. Those arguments are used here. The continuation gives a common accounting of internal edges, the bound for vertices without twins, the [shared-vertex construction and large ranks](https://github.com/1337isnot1337/solved-conjectures/issues/1514#issuecomment-7640260467) and the [four-part proof](https://github.com/1337isnot1337/solved-conjectures/issues/1514#issuecomment-7640378058). The earlier [factorial construction](https://github.com/1337isnot1337/solved-conjectures/issues/1514#issuecomment-7640163248) gives a weaker upper bound from four parts onward.

## Mathematical checks

These checks are by the worker completing the proof. There is no independent review. The shared Lean package does not cover this result. The [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) is recorded separately.

1. **Size of the error.** The core theorem with deficit $`O_r(n\log n)`$ loses $`O_r(n^{1-1/r}\log n)`$ vertices. Multiplying this loss by another logarithm still gives $`o(n)`$. Balancing the parts costs a relative error of $`o(1/\log n)`$. Edges between two high-degree outside vertices assigned to one part would give a forbidden clique. Thus the error from internal edges is linear or smaller even when the square of the number of outside vertices is large.
2. **Minimality.** The unseen clique witnessing a missed outside vertex can contain several other outside vertices. Each of them is seen by the very core vertex whose cover is being tested. Shrinking to a minimal unseen clique must retain the missed vertex. This is what permits a sum over minimal covers only.
3. **Simultaneous estimates.** Pair choices are made before counting the larger hyperedges. The marks and covers of tagged triples are chosen separately at each leaf. They supply deterministic bounds on that leaf's product and require no probabilistic independence between parts. A pair tree of variable depth still has leaf weights summing to one at weight $`2^{-p}`$.
4. **Four parts.** Projecting a minimum cover of the tagged triples gives secondary marks. Its cost is canceled by the negative exponent of the tagged cover number. Omitting a vertex can shrink a tagged triple to a pair, so tags must survive the shrink. The branch using a factor $`tu`$ needs a primary mark and another mark on one vertex. Two secondary marks alone are insufficient. The remaining branches allow several secondary marks on a vertex.
5. **Maximality and twins.** The base word and its one-coordinate changes ensure all the needed witnesses simultaneously. Every missing edge incident to the core is blocked before the outside is completed. Distinctions between outside vertices are witnessed on the core. They survive any order of saturation.

## Finite checks

From this directory run `python3 check_twins.py` with assertions enabled. The [script](check_twins.py) uses only the standard library. The December 12, 2026 homelab run checked the branching ratios with rational bounds. It examined 216 possible local four-edge patterns with fewer than two primary marks after the pair restrictions. It checked the residual estimate on all 1,450 antichains of triples and four-sets on five vertices, in 45,409 choices of the family and primary support, using the fewest additional marks needed to satisfy the four-edge condition.

A subset enumeration checked the clique search on all 32,768 pairs of a labeled five-vertex graph and a vertex subset. For the following examples the script tested clique avoidance and distinct neighborhoods before and after greedy saturation. It checked all missing pairs incident to the core before saturation and all missing pairs afterwards.

| Parts | Vertices | Outside | Initial deficit | Final deficit |
| --- | --- | --- | --- | --- |
| 2 | 64 | 24 | 372 | 325 |
| 3 | 96 | 27 | 630 | 504 |
| 4 | 132 | 64 | 1892 | 1110 |
| 5 | 171 | 85 | 3292 | 1589 |
| 6 | 252 | 126 | 7263 | 2991 |

The general result rests on the proofs. These finite tests are safeguards against errors in the branching and construction rules.

## Bounded prior-resolution search

The December 12, 2026 intake and publication screens used the two authors, title, DOI and arXiv identifier, both problem numberings, twins and equal neighborhoods, twin-free saturated graphs, maximal triangle-free and clique-free graphs, and sharp strong Turán stability. The project screen included both permanent branches (refresh at `68cd93d75` and `425c8cf45`), issue and PR histories including closed work, and coordination. [Issue 1514](https://github.com/1337isnot1337/solved-conjectures/issues/1514) is the existing research thread. [Issue 1458](https://github.com/1337isnot1337/solved-conjectures/issues/1458) and [issue 1579](https://github.com/1337isnot1337/solved-conjectures/issues/1579) concern chromatic constraints.

- I checked the primary versions above, arXiv searches and the authors' publication listings, available forward citation records including 12 Semantic Scholar entries on the preprint, 9 OpenCitations entries on the journal paper and 10 Semantic Scholar entries on the structural input. Citation lists overlap. [Calbet](https://arxiv.org/abs/2411.19267) studies the **minimum** edge count of twin-free saturated graphs. [Caro–Wei and Turán stability](https://arxiv.org/abs/2407.17363), [exact stability](https://arxiv.org/abs/2004.10685) and [making graphs multipartite](https://arxiv.org/abs/1910.00028) address other measures of distance from an extremizer. [Hypergraph stability](https://arxiv.org/abs/2211.02838) concerns a different extremal quantity. The [Open Math Agents record](https://github.com/lefttosolve2/open-math-agents/issues/236913) referring to this paper concerns [a chromatic question](https://mathoverflow.net/questions/145451).
- I checked DataCite including Zenodo, figshare, ResearchGate and Valency coverage, Omega issues, PRs, problem records and research listings, Principia solution sources at `a1b337195`, Formal Conjectures sources at `9c07ad104` and PRs, Mathlib's graph index, personal repositories and Open Math Agents. Other searches covered Hexagon, Palomar, Justin Sun submissions, the OpenAI manuscript index, MathDiscoveries, Graph Theory AI, Open Problems Catalog, Count-ex-machina, MathOverflow, aiXiv and Erdős Problem a Day. This is a named journal question. I found no matching numbered Erdős problem. I checked related Erdős records including [problem 23](https://www.erdosproblems.com/23) and its forum.
- I found no earlier resolution of this threshold in those searches. Coverage is incomplete. OpenAlex and some Semantic Scholar queries were rate-limited. Lee Marshall's repository and releases returned 404. Some author and Erdős endpoints failed, large aggregate trees were truncated, and Wikipedia and social searches had limited coverage. The separate Omega Problems tree and OpenAI contents index were available. Search results and indexes cannot establish priority.
