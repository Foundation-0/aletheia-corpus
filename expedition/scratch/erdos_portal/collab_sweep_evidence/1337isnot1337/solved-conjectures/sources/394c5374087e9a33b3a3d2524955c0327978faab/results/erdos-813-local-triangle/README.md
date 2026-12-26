# Erdős–Hajnal local triangles and global cliques

**Partial result on [Erdős problem 813](https://www.erdosproblems.com/813).** Suppose every seven vertices of an $`n`$-vertex graph contain a triangle. Then the graph has a clique of order at least $`c n^{8/19}`$ for an absolute constant $`c>0`$.

**Lean status:** none.

Let $`h(n)`$ be the minimum clique number over these graphs. The open part of the question asks whether there is an absolute $`\varepsilon>0`$ such that $`h(n)=O(n^{1/2-\varepsilon})`$. The lower bound here still permits such a construction.

## Why the exponent is 8/19

Pass to the complement $`G`$ and write $`A=\alpha(G)`$. Each seven vertices now contain an independent triple. If $`G`$ has a four-clique, the graph outside it is triangle-free and gives $`A\gg\sqrt n`$. Otherwise $`G`$ contains neither a four-clique nor the seven-vertex Moser spindle. For **every** graph avoiding those two subgraphs we prove

```math
\overline d(G)\ll A^{11/8}.
```

The independent set bound in terms of average degree gives $`n\le A(1+\overline d(G))\ll A^{19/8}`$. An independent set in $`G`$ is a clique in the original graph.

The proof first selects expanding subsets of vertex neighborhoods. It weights each selected neighbor by its contribution to the sum of squared common-neighbor counts. A second selection keeps the center of a configuration available for counting. Varying the expansion factor with the common-neighbor count makes the losses summable.

## Reading and checking the proof

1. Read Sections 1–3 of [the two-threshold argument](TWO-THRESHOLDS.md) for the selections and the counting estimates. Its Sections 4–5 give an earlier bound and can be skipped.
2. Read [the weighted proof](WEIGHTED.md) for the degree theorem, then [the complement argument](TWO-THRESHOLDS.md#6-the-seven-vertex-condition) with the exponent above.
3. See [sources and author checks](TWO-THRESHOLDS-AUDIT.md) and [the finite checks](check_two_thresholds.py). The written proof is self-contained apart from standard graph inequalities and Hall's theorem. No independent review or Lean formalization has been performed.

The argument builds on [Bucić and Sudakov](https://doi.org/10.1007/s00493-023-00023-w) and [Demin](https://doi.org/10.5281/zenodo.25079451). Their lower exponents are $`5/12`$ up to subpolynomial factors and $`23/55`$ up to logarithmic factors, respectively. The new estimate has an absolute constant and no logarithmic loss.

[Research issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925) · [Research version](https://github.com/1337isnot1337/solved-conjectures/tree/6088c676bd10047ea6de28f2625f7fd7c89beb6c/research/erdos-813-local-triangle)

Please credit the original problem to Erdős and Hajnal and cite Cinna Davis and the [project](https://itsdavis.com/) for the [weighted bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-813-local-triangle/WEIGHTED.md).
