# Erdős’s distinct products problem at even orders

**Partial theorem.** Suppose no two disjoint sets of $`r`$ members of $`A\subseteq\{1,\ldots,n\}`$ have equal products. For every fixed even $`r\ge4`$,

```math
|A|\le \pi(n)+O_r\left(\frac{n^{1/2+2/(3r)}}{(\log n)^{3/2+2/r}}\right).
```

[Proof](PROOF.md) · [Sources and audit](AUDIT.md) · [Finite checks](check_rainbow.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1163)

[Erdős #425(ii)](https://www.erdosproblems.com/425) asks for exponent $`1/2+1/(2r)`$ under the stronger hypothesis that even overlapping subsets have different products. The gap in our exponent is $`1/(6r)`$. The question remains open.

| Fixed order | Error bound here | Power sought by Erdős |
| --- | --- | --- |
| 4 | $`O(n^{2/3}/(\log n)^2)`$ | $`5/8`$ |
| 6 | $`O(n^{11/18}/(\log n)^{11/6})`$ | $`7/12`$ |
| 8 | $`O(n^{7/12}/(\log n)^{7/4})`$ | $`9/16`$ |

The disjoint hypothesis is the one used in [Pach's 2015 Theorem 4.1](https://doi.org/10.1016/j.jnt.2015.05.018). Compared with its error of order $`n^{2/3}`$, the theorem saves two powers of the logarithm at order four and a power of $`n`$ at all higher even orders. The same bound holds when no product of $`2r`$ distinct members is a square.

## Why the graph has two copies of the same vertex set

The hard integers have three factors. For two of them, $`xyz`$ and $`x'y'z`$, crossing the second factors gives

```math
\frac{xyz}{x'y'z}=\frac{x/y'}{x'/y}.
```

Join the pairs $`(x,y')`$ and $`(x',y)`$ in two copies of the same set, and color the edge by $`z`$. The two vertex sets have equal size even if the first two factors range over very different scales. Around a cycle the ratios cancel. Distinct colors ensure that the resulting equality uses distinct integers. The proof applies [Janzer's rainbow cycle theorem](https://arxiv.org/abs/2006.01062) and controls the number of possible factors near the balanced scale by maximizing the largest one.

**Lean status:** none. The result has a written proof and author-side checks. There has been no independent review. The finite checks are supplementary.

## Attribution

This argument was developed by OpenAI Codex in Cinna Davis's Solved Conjectures project. The question is due to Paul Erdős. The [audit](AUDIT.md) identifies the earlier results and graph theorems used here. If you use this result, please cite [Cinna Davis](https://itsdavis.com/) and [this proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-425-even-products/PROOF.md), with credit to the original sources for their contributions.
