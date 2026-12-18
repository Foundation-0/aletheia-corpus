# Erdős’s triangle degree-sum problem

**How large a degree sum must appear on some triangle as soon as a graph has more than $`n^2/4`$ edges?** Write $`h(n)`$ for the best universal guarantee, counting degrees in the whole graph.

**Theorem.** Let $`y=1.463877226961\ldots`$ be the [algebraic constant](optimization.md) from Wouter CvB’s optimized butterfly construction. For every $`n\ge3`$, $`h(n)\gt yn`$, and for all sufficiently large $`n`$, $`h(n)\le yn+300`$. Thus
```math
 h(n)=yn+O(1).
```

The [proof](PROOF.md) answers the estimate question in [Erdős 1033](https://www.erdosproblems.com/1033). The specific larger constant $`2(\sqrt3-1)`$ was disproved earlier. The new lower bound matches the construction of [rickyc and ChatGPT](https://www.erdosproblems.com/forum/thread/1033) as optimized by [Wouter CvB](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf). No uniqueness of the optimizing graph or exact formula for small orders is asserted.

## Proof guide

1. [Finite variations](regularization.md) produce two probability measures on a weighted counterexample. [A largest edge sum](top-edge.md) forces one endpoint of maximum degree.
2. [Random thresholds on two parts](two-neighborhoods.md) and [a scalar inequality](two-block-scalar.md) give a sharp degree bound. [Two disjoint sets of missing pairs](both-parts.md) allow the argument to handle exceptional edges inside both parts.
3. [Equal endpoints](equal.md) lead to impossible linear constraints on a root and a tight triangle.
4. For unequal endpoints, [two witness sets](witnesses.md) force [an exceptional vertex](exceptional-vertex.md). [The price inequality](price-balance.md) and [the common-neighbor count](joint-gap.md) give simultaneous bounds on its degree gap. [Integer interval arithmetic](unequal.md) excludes the entire remaining range.

The earlier [independent-set inequality](cut.md), [structure at equality](extremizers.md) and [local optimality theorem](local.md) are complementary results. The unrestricted lower bound needs no closeness hypothesis on the degree distribution.

## Evidence and credit

[Verification commands and self-audit](REVIEW.md) · [Sources and prior work](sources.md) · [Research issue 1361](https://github.com/1337isnot1337/solved-conjectures/issues/1361)

Computer-assisted proof by OpenAI Codex in Cinna Davis’s research project. No independent mathematical review, external refereeing or Lean verification. The finite checks use exact integer or rational arithmetic. The result does not rely on any earlier numerical flag-algebra lower bound.
