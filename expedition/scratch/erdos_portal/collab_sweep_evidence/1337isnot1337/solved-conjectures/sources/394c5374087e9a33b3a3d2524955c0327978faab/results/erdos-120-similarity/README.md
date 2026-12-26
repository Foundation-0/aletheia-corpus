# Erdős similarity for two summands with one unrestricted

[Written proof](SUMSETS.md) · [Source and proof audit](AUDIT.md) · [Exact checks](check_sumsets.py) · [Issue 532](https://github.com/1337isnot1337/solved-conjectures/issues/532)

**Partial result on [ProofAtlas rank 500](https://www.proofatlas.ai/open-problems/#problem-erd-s-similarity-conjecture), 14 December 2026.** For any infinite set $`Y\subset\mathbb R`$, there is a compact set of arbitrarily near-full measure in $`[0,1]`$ that avoids all nonconstant affine images of
```math
\{1/n!:n\ge1\}+Y.
```
In particular the gaps between successive scales in $`Y`$ may grow arbitrarily fast.

**General theorem.** Let $`X`$ contain finite sets $`P`$ of sizes $`m\to\infty`$. Write $`R(P)`$ for diameter divided by minimum separation. If along these sets
```math
\log R(P)=o\left(\frac{m^2}{\log m}\right),
```
then for every infinite $`Y`$ and every $`\eta>0`$ one compact subset of $`[0,1]`$ of measure greater than $`1-\eta`$ avoids all translates of $`t(X+Y)`$ and $`t(X-Y)`$ for every real $`t\ne0`$.

For the first $`m`$ reciprocal factorials the minimum gap is at least $`1/m!`$, giving $`\log R(P)\le m\log m`$. Another example is $`X=\{2^{-n^\alpha}:n\ge1\}`$ for every fixed $`1\le\alpha\lt2`$. Successive ratios are at most one half and the minimum gap among the first $`m`$ terms is at least $`2^{-m^\alpha}`$. No assumption about the order of the points of $`X`$ occurs in the theorem.

## Why one unrestricted summand is possible

Choose $`k`$ points from $`Y`$ very near a limit point. Each of the $`m`$ well-separated points from $`X`$ now gives a row of $`k`$ points with the same tiny offsets. In each interval at the scale of the row separation, delete a short arc modulo a randomly chosen period. An interval works for every translation of its row if the phases of those offsets fill the circle up to a small error.

The key is to sample frequencies by adding integer multiples of the reciprocal offsets. One offset at a time, an independent integer gives the corresponding phase a chance to hit any chosen arc. At the same time a single matrix of $`k^2`$ circle coordinates controls the response to changing the dilation in **all** intervals. The logarithm of the number of tests is of order at most $`k^2\log k+\log R(P)`$, even if the second summand is arbitrarily sparse. The gain in the probability estimate is proportional to $`mk`$.

## Scope

[Mora Cuellar, Iosevich, Kulkarni, Rojas Aravena and Yavicoli, Theorem 2](https://arxiv.org/pdf/2607.03584v2) allow an arbitrary infinite summand when the other contains a lacunary sequence of at most exponential decay. The theorem above allows much faster decay and finite configurations at changing scales. The [comparison](AUDIT.md) also treats their two counting criteria.

The [original conjecture](https://users.renyi.hu/~p_erdos/1974-27.pdf#page=8) concerns every infinite set. The two-summand question for arbitrary $`X,Y`$ and the original conjecture remain open here. Avoiding a sumset gives no avoidance conclusion for a summand by itself. In particular we do not settle the reciprocal factorial sequence alone. Written argument with author checks only. No independent review or Lean verification.

**Lean status:** none.
