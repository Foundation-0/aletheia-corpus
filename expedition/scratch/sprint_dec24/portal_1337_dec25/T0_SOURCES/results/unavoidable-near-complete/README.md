# Unavoidable hypergraphs near complete density

**Written proof, 12 December 2026.** This answers [Bucić, Draganić, Sudakov and Tran, Question 6.5](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=29), the near-complete range of the Chung–Erdős problem. [Proof](proof.md) · [Sources and checks](sources.md) · [Issue 1848](https://github.com/1337isnot1337/solved-conjectures/issues/1848)

## Order of the largest unavoidable pattern

Fix an integer $`r\ge3`$. Let $`N=\binom nr`$, and write $`m=N-e`$ for the number of missing edges. Let $`\mathrm{un}_r(n,e)`$ be the largest size in edges of **one** simple r-uniform hypergraph that occurs in **every** n-vertex host with e edges. Copies need not be induced.

For every fixed $`0\lt\delta\lt1`$, uniformly for $`e\ge\delta N`$,
```math
 \boxed{\displaystyle
 \mathrm{un}_r(n,e)\asymp_{r,\delta}
 \min\left\{n^r,\frac{n^{r+1}\log n}{m}\right\}.}
```
Interpret the fraction as infinity at zero. In particular this covers every sequence $`m=o(N)`$, as asked in Question 6.5. The transition is at order $`n\log n`$ missing edges, independent of the uniformity.

## When the answer is close to all edges

For $`1\le m\le n\log n`$ we also obtain
```math
 N-\mathrm{un}_r(n,N-m)\asymp_r
 \left(\frac{m}{\log(2m)}\right)^r .
```
This difference is the minimum size of a universal r-graph on exactly n vertices for all n-vertex m-edge r-graphs. At m zero it vanishes.

## Method and scope

For few deletions we use the [graph theorem of Bucić, Draganić and Sudakov](https://arxiv.org/pdf/1912.04889#page=2) on the pairs covered by the missing edges. With more deletions we pack many copies of the same complete r-partite hypergraph. The estimate tracks the fraction of missing edges through each choice of a vertex class. This gives the logarithmic factor even as the edge density tends to one. A random host gives the matching upper bound.

The results are up to constant factors. They leave the exact constants and the other densities of Question 6.1 separate. The [dense power range](https://github.com/1337isnot1337/solved-conjectures/pull/1745) in Conjecture 6.2 has vanishing density. The uniform two-sided estimate is [proved in Lean](FORMALIZATION.md) for all sufficiently large n, by a partly different argument. The complementary estimate is not formalized. No independent mathematical review.
