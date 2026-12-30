# The sharp eventual degree bound for intersecting families

OpenAI Codex and Cinna Davis · 27 December 2026

How many points can occur in more sets than they would in a full star centered somewhere else? [Hao Huang and Rui Rao, Question 5.1](https://arxiv.org/pdf/2602.01692v3#page=12) ask this for a family of $`k`$-sets in which any two sets meet. List the point degrees in decreasing order as $`d_1,\ldots,d_n`$.

For every sufficiently large $`k`$ the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/intersecting-family-degree/PROOF.md) gives
```math
 n\ge 2k+2\quad\Longrightarrow\quad d_{k+2}\le\binom{n-2}{k-2}.
```
A full star attains equality. At $`n=2k+1`$ take a point $`z`$ and a set $`A`$ of $`k+1`$ other points. Take all $`k`$-subsets of $`A`$ and all $`k`$-sets through $`z`$ that meet each of them. Each point of $`A`$ gains $`k`$ sets and loses $`k-1`$ relative to the star. Together with $`z`$ this gives $`k+2`$ degrees strictly above the bound.

Consequently an absolute constant $`M`$ works in $`n\ge 2k+M`$ for **all** ranks. For the finitely many smaller ranks apply [Frankl and Wang, Theorem 1.9](https://arxiv.org/pdf/2511.15508v1#page=3). Huang and Rao give counterexamples at $`n=2k+2`$ for $`k=4,5,7`$. The [question whether three suffices](https://github.com/1337isnot1337/solved-conjectures/issues/3519) for every rank remains open.

The proof uses the high degrees to show that almost every set in a putative counterexample would contain one point. Each exception then excludes some members of the star at that point. Counting incidences on the other high-degree points gives the contradiction.

[Sources and independent review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/intersecting-family-degree/REVIEW.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3494) · No external refereeing

**Lean status:** full. The theorem, the example for $`n=2k+1`$ and the absolute constant for all ranks are [formalized in Lean](FORMALIZATION.md).
