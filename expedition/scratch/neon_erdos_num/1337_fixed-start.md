# Superpolynomial divisibility with the first factorial prescribed

For $`a\ge1`$ and a prime $`p`$ let $`f(a,p)`$ be the supremum of the valuations at $`p`$ of nonempty finite sums of distinct factorials with smallest index $`a`$.

**Theorem.** For an absolute $`c>0`$ and all sufficiently large primes $`p`$,

```math
 f(1,p)\ \ge
 \ \exp\left(c\,\frac{(\log p)^2}{\log\log p}\right).
```

In fact the same estimate holds simultaneously for every $`1\le a\le p/2`$. Thus one can fix the first factorial in advance and make the attainable valuation exceed any fixed power of $`p`$ for all sufficiently large primes. This leaves open whether any **single prime** permits unbounded valuation with a fixed start.

## 1. Covering a growing number of digits

For $`s\equiv0\bmod p`$ and $`0\le i<p`$ put

```math
 P_i(s)=\prod_{j=1}^i(s+j),\qquad P_0(s)=1 .
```

In such a row, even for $`s\in p\mathbb Z_p`$, each consecutive segment consists of units, and successive ratios increase by one. For any finite modulus $`p^e`$ we may choose an ordinary integer representative of $`s`$ modulo that modulus.

There is an absolute $`c_0>0`$ such that for

```math
 H=\left\lfloor c_0\frac{\log p}{\log\log p}\right\rfloor
```

and all sufficiently large primes, the subset sums in **each** consecutive segment of $`\lfloor p/3\rfloor`$ terms from this row cover every residue modulo $`p^{2H}`$. Indeed apply [the short-products theorem](hankel.md) with $`q=p^{2H}`$. For large $`p`$ we have $`\log\log q\le 3\log\log p`$, so the logarithm of the length required there is at most $`C\sqrt{6c_0}\log p`$. Choose $`c_0`$ small enough to make $`C\sqrt{6c_0}<1/2`$. The assertion follows. In particular, Durfee's covering depth $`L_p`$ from [Theorem 3.9](https://github.com/AstroCat93/erdos-404-research/blob/34fbac84c009607b87a970dd72713b95a5cc41bd/note.md#L455) is at least $`2H`$, by taking $`s=-p`$.

We shall also use the one-digit version. There is an integer

```math
 T=\left\lceil\exp\big(C\sqrt{\log p\,\log\log p}\big)\right\rceil=p^{o(1)}
```

such that the subset sums of any $`T`$ consecutive terms in the row cover the field. The same applies to any run of $`T`$ units with consecutive integer ratios.

## 2. Transfer to factorials

Here is the block transfer of [Durfee, Theorem 3.9(c)](https://github.com/AstroCat93/erdos-404-research/blob/34fbac84c009607b87a970dd72713b95a5cc41bd/note.md#L455), using the preceding uniform bound. Write

```math
 V_m=v_p((mp)!)=m+v_p(m!),\qquad
 V_{m+1}-V_m=1+v_p(m+1).
```

The terms at indices $`mp,\ldots,mp+p-1`$ are $`(mp)!P_i(mp)`$. If the previous sum is divisible by $`p^{V_m}`$, the next task is to cancel its quotient modulo $`p^{1+v_p(m+1)}`$. The common factor $`(mp)!/p^{V_m}`$ is a unit. Thus the row gives every choice needed whenever the jump is at most $`2H`$.

Start with the required term $`a!`$ for $`1\le a\le p/2`$. The terms at indices $`a+1,\ldots,p-1`$ suffice to reach $`V_1=1`$ by the one-digit version. Then process rows $`m=1,\ldots,p^{2H}-2`$. Every jump here is at most $`2H`$. For the last row $`m=p^{2H}-1`$, ask only for $`2H`$ further digits, since the actual jump is $`2H+1`$. This gives a sum ending before $`p^{2H+1}`$ with valuation at least

```math
 V_{p^{2H}-1}+2H=\sum_{j=1}^{2H} p^j.
```

The equality follows by summing the floors in the factorial valuation formula. This proves the stated estimate after decreasing the absolute constant. All factorials used have different indices and positive signs.
