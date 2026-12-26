# When do dense saturated graphs force twins?

A maximal $`K_{r+1}`$-free graph has no clique of order $`r+1`$, but adding any missing edge creates one. Two vertices are twins if they have the same neighbors. How many edges must one give up from the Turán bound $`t_r(n)`$ to avoid **every** pair of twins?

**Answer to Tyomkyn and Uzzell's [Problem 5.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22).** For every fixed $`r\ge2`$ the smallest possible deficit at order $`n`$ is

```math
 c_r n\log_2 n+O_r(n),\qquad
 c_r=\begin{cases}
 1 & r=2,
 \\2/\log_2 6 & r=3,
 \\1/\log_2(r-1) & r\ge4 .
 \end{cases}
```

Thus $`c_r`$ is the requested supremum. The formula covers all sufficiently large orders. It also answers [Problem 3.12 in the preprint](https://arxiv.org/pdf/1409.8665v1#page=11).

The proof starts with a large complete multipartite subgraph. To distinguish vertices within each part we must give them different neighborhoods outside. Saturation makes each missed set a minimal cover of certain cliques. A clique permitting many choices in one part restricts the choices in others. Counting the covers across all parts at once gives the sharp constants.

1. [Threshold theorem and proof](PROOF.md) turns the counting bound into a bound on missing edges. It also gives a bound for the number of vertices without twins.
2. [Counting minimal covers](COVERS.md) proves the simultaneous inequality, including the extra counting step needed for four parts.
3. [Matching examples](CONSTRUCTIONS.md) use an outside vertex shared by many cliques from four parts onward.
4. [Sources and checks](REVIEW.md) gives credit for the [two- and three-part arguments](https://github.com/1337isnot1337/solved-conjectures/issues/1514#issuecomment-7635825934) and explains the [finite checks](check_twins.py).

**Scope and verification.** Written proof with finite checks. No independent review. The shared Lean package does not cover this result. The exact minimum number of vertices with twins in Question 5.3 is a separate problem.

Please credit Mykhaylo Tyomkyn and Andrew J. Uzzell for the problem and Popielarz, Sahasrabudhe and Snyder for the structural input. For this proof, cite [Cinna Davis's project](https://itsdavis.com/) and [the research record](https://github.com/1337isnot1337/solved-conjectures/issues/1514).

## External Lean proof of the mission goal

[Sharp Turán deficits for twin-free saturated graphs](../../integrations/prove2me/missions/tyomkyn-uzzell-twins/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_deficit.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers the two-sided bound, up to a linear error, on the least Turán deficit of a twin-free maximal $`K_{r+1}`$-free graph, for each $`r\ge2`$ and all large $`n`$. It gives the supremum the source asks for. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
