# Exact intersections in the Property B problem

## Scope and attribution

[ProofAtlas 433](https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-property-b-hypergraph-size-problem) asks for the order of the smallest number of edges in a uniform hypergraph without a proper two-coloring. [Erdős and Lovász, printed page 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) suggest order $`n2^n`$. The [problem statement](README.md) gives the equivalence with chromatic number three and the [original audit](AUDIT.md) gives the background for the [internal codegree theorem](CODEGREES.md). These new results concern **exact** intersections. Neighbors must contain a given set and avoid every other point of their center. They can be chosen without repeating any neighbor across centers.

The [single-center argument](https://github.com/1337isnot1337/solved-conjectures/commit/3315c499dd6a23e2a34d9071bd618692fb339306), [simultaneous choices](https://github.com/1337isnot1337/solved-conjectures/commit/1f887ccc05d12836b629f186c3f4639b16d3362e) and [spreading argument](https://github.com/1337isnot1337/solved-conjectures/commit/d890a08a62945acdd1987e97d5f49e14d03ca300) are the work of Astra worker 3, batch 687c9c5bbd, for Cinna Davis’s project. A separate Codex worker read the proofs for publication on 15 December 2026 UTC. No external refereeing, Lean verification or priority claim.

## Source comparisons

* [Grill and Linzmayer, version 3](https://arxiv.org/abs/2403.05674v3) review the asymptotic bounds and improve finite estimates. [Cherkashin and Kozik](https://arxiv.org/abs/1310.1368) obtain the general lower bound by random greedy coloring. None of the three contact arguments changes either general bound.
* [Ferber and Shapira, Proposition 1.1](https://arxiv.org/abs/1903.04968) count ordered pairs of edges meeting at a single vertex. Here one needs control of the distribution across centers, repeated intersections with many edges and avoidance of points already used too often. The [earlier neighborhood argument](https://github.com/1337isnot1337/solved-conjectures/blob/d890a08a62945acdd1987e97d5f49e14d03ca300/research/erdos-901-property-b/CONTACTS.md) provided a collection at each center separately.
* The [explicit construction](https://doi.org/10.5281/zenodo.25143688) concerns overhead in constructing examples. The [balanced coloring record](https://doi.org/10.5281/zenodo.25118041) addresses degree thresholds, including a balanced problem on twice the uniformity in vertices. These comparisons use the deposit abstracts.
* The [December 14 venue screen](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-7717202150) and publication search covered the original problem and alternatives under Property B, non-two-colorable families, singleton intersections and the quantitative Lovász criterion. The refresh included the two repository branches, issues and pull requests, arXiv, OpenAlex, DataCite, Hexagon, Palomar, personal repositories and formal-conjecture and AI proof indexes. Some site and citation searches returned only metadata. No prior statement supplying these simultaneous restrictions or established resolution of the order problem was identified.

## Checks of the arguments

1. [Single center](DENSE-CONTACTS.md). In the upper tail the weighted sum costs at most $`2n^{\alpha+3P}`$ and the cutoff contributes $`n^{-16\log 2}`$. The large-intersection sum has power $`3\alpha+\gamma-d-1\le -7\gamma`$ before logarithms. The matching estimate needs the divisor $`(\log n)^{r-1}`$ in $`M_r`$. It cancels all but one logarithm per block of the matching, and the factorial absorbs the remaining one. This retains the log loss in the double-contact estimate.
2. **Conditioning.** The marks are fixed before completing the coloring. Given the avoidance events outside the directed list, failure requires the prescribed sign on all marks. With that sign fixed, every conditioned opposite event meeting the free set is impossible. Flipping any remaining free points away from the center sign preserves all same-sign avoidances. Induction now uses the sum over the directed list. For the subsequent draws the expected product costs at most one half for each distinct exterior vertex, even with repeated uses.
3. [Simultaneous choices](CROSS-CENTERS.md). The display probability charges row selection once per distinct intersection and sampling once per edge. Accordingly the label count is per block of the partition. At its first charge a pattern has fewer than $`2^{\beta n}`$ other realizations. It can only lose realizations later. The deletion rule quantifies over every allowed forbidden set, so the arrays can be selected successively without invalidating witnesses.
4. [Spreading](SPREAD.md). A balanced restriction changes a specified sign event on at most one quarter of its vertices by a factor at most two. The stronger monochromatic estimate excludes centers meeting the forbidden set in at least $`\rho n`$ positions with high probability. Center survival can depend on the outside event. Using the joint probability in the new weight cancels the survival factor in the conditional draw bound. Earlier rounds consume a vanishing fraction of each pool even when $`\alpha=1`$. A vertex that reaches $`N`$ uses is barred from the next round onward and has fewer than $`3N`$ uses altogether.

## Why the arrays alone cannot settle the order

Here is the [author’s example](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-7717738951). Put $`k=\lfloor n/4\rfloor`$ and $`L=\lfloor2^n/(32n)\rfloor`$. Start with a square array of $`k^2`$ distinct points. Make $L$ centers per row by adding $`n-k`$ private points to that row. Make $L$ neighbors per column by adding the same set of $k$ points outside the array to every column, then adding $`n-2k`$ private points per neighbor. All private sets are disjoint. This gives $`2kL`$ edges. Putting both signs among the private points of each edge gives a proper two-coloring for large $n$.

Yet this family has the three kinds of extracted structure even for $`\alpha=1/2`$. At each center, the neighbors of a fixed index across columns form one collection, with $k$ distinct singleton contacts and a common exterior set of size $k$. This gives $L$ disjoint collections. For the simultaneous arrays choose

```math
 \left\lfloor\frac{L}{2k\lceil n^b\rceil}\right\rfloor
```

centers per row. At each column give each chosen center $`\lceil n^b\rceil`$ distinct neighbors without reuse. All other chosen centers on the same row agree on every intersection in the entire array, and each contact vertex is used at exactly a $`1/k`$ fraction of the centers. These counts meet the polynomial losses in the three statements for every fixed positive slack. Thus an argument using only these conclusions would admit this colorable family.

## Exact finite examples

From the repository root use Python 3.12.

```sh
python3 -I -B -O results/erdos-901-property-b/check_dense_contacts.py
python3 -I -B -O results/erdos-901-property-b/check_cross_centers.py
python3 -I -B -O results/erdos-901-property-b/check_spread.py
```

The [first script](check_dense_contacts.py) checks 6,240 capped families, 36 matching bounds and weighted drawing at probability $`43/81`$. The [second](check_cross_centers.py) checks 2,520 arrays, 5,281 display probabilities, 30 pattern bounds and 11,520 first-deletion counts. The [third](check_spread.py) checks 5,523 sign counts, 15 joint moments and 11,736 load transitions. These computations illustrate finite inequalities. The asymptotic estimates have written proofs.
