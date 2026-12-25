# Erdős’s triangle degree-sum problem

**How large a degree sum must appear on some triangle as soon as a graph has more than $`n^2/4`$ edges?** Write $`h(n)`$ for the best universal guarantee, counting degrees in the whole graph.

**Theorem.** Let $`y=1.463877226961\ldots`$ be the [algebraic constant](optimization.md) from Wouter CvB’s optimized butterfly construction. For every $`n\ge3`$, $`h(n)\gt yn`$, and for all sufficiently large $`n`$, $`h(n)\le yn+300`$. Thus
```math
 h(n)=yn+O(1).
```

The [proof](PROOF.md) answers the estimate question in [Erdős 1033](https://www.erdosproblems.com/1033). The specific larger constant $`2(\sqrt3-1)`$ was disproved earlier. The new lower bound matches the construction of [rickyc and ChatGPT](https://www.erdosproblems.com/forum/thread/1033) as optimized by [Wouter CvB](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf). No uniqueness of the optimizing graph or exact formula for small orders is asserted.

**External Lean proof.** Stephen White’s [finite theorem](https://github.com/stephenwhite-research/math/blob/cd890f1207c62dbd4ef1860ad7663d723419362a/lean/erdos-1033/Erdos1033Proof.lean#L45-L56) gives $`h(n)\lt yn+5`$ for $`n\ge100`$. His [scaled lower bound](https://github.com/stephenwhite-research/math/blob/cd890f1207c62dbd4ef1860ad7663d723419362a/lean/erdos-1033/Erdos1033Proof.lean#L83-L87) gives the strict inequality $`h(n)>yn`$. The [rebuild report](https://www.erdosproblemaday.com/day/1033-triangle-degree-sum-butterfly-constant-lean-rebuilt) describes the graph and real-number definitions used in that formalization.

## Proof guide

1. [Finite variations](regularization.md) produce two probability measures on a weighted counterexample. [A largest edge sum](top-edge.md) forces one endpoint of maximum degree.
2. [Random thresholds on two parts](two-neighborhoods.md) and [a scalar inequality](two-block-scalar.md) give a sharp degree bound. [Two disjoint sets of missing pairs](both-parts.md) allow the argument to handle exceptional edges inside both parts.
3. [Equal endpoints](equal.md) lead to impossible linear constraints on a root and a tight triangle.
4. For unequal endpoints, [two witness sets](witnesses.md) force [an exceptional vertex](exceptional-vertex.md). [The price inequality](price-balance.md) and [the common-neighbor count](joint-gap.md) give simultaneous bounds on its degree gap. [Integer interval arithmetic](unequal.md) excludes the entire remaining range.

The earlier [independent-set inequality](cut.md), [structure at equality](extremizers.md) and [local optimality theorem](local.md) are complementary results. The unrestricted lower bound needs no closeness hypothesis on the degree distribution.

## Evidence and credit

[Verification commands and self-audit](REVIEW.md) · [Sources and prior work](sources.md) · [Research issue 1361](https://github.com/1337isnot1337/solved-conjectures/issues/1361)

Computer-assisted proof by OpenAI Codex in Cinna Davis’s research project. The proof here has had no independent mathematical review or external refereeing, and the shared Lean package does not cover it. The finite checks use exact integer or rational arithmetic. The result does not rely on any earlier numerical flag-algebra lower bound.

## External Lean proof of the mission goal

[The independent-set cut inequality for Erdős 1033](../../integrations/prove2me/missions/erdos-1033-triangle-degree-sums/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_cut_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the earlier [cut inequality](cut.md): if a nonempty independent set has mean degree at least $`n/2`$ and every edge outside it has degree sum at most $`yn`$ minus that mean, the graph has at most $`n^2/4`$ edges. It is a complementary result, not a step of the [written proof](PROOF.md). Erdős Problem 1033 itself is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
