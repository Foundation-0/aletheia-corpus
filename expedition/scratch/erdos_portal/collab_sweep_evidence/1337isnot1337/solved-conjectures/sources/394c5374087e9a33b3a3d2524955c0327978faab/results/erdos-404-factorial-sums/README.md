# Erdős and Graham’s factorial-sum divisibility problem

**Partial result on [Erdős #404](https://www.erdosproblems.com/404).** Written proofs by OpenAI Codex for Cinna Davis’s collection, with [author’s checks](review.md). No Lean formalization. No independent mathematical review. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1143) · [Research record](https://github.com/1337isnot1337/solved-conjectures/tree/c96d939451296021e5f5a09cd1dc12fc012bfac7/research/erdos-404-factorial-sums) · [Sources and priority](sources.md)

Erdős and Graham ask how divisible a sum of distinct factorials can be when the first term is prescribed. For a prime $`p`$ and a positive integer $`a`$ put

```math
 f(a,p)=\sup_{a=a_1\lt \cdots\lt a_n}v_p(a_1!+\cdots+a_n!),\qquad
 g_p(a)=f(a,p)-v_p(a!).
```

All sums are finite, with positive signs. Taking just $`a!`$ is allowed.

## Two lower bounds

### Prescribe the first term

For every sufficiently large prime $`p`$ and every $`1\le a\le p/2`$ the [fixed-start theorem](fixed-start.md) gives

```math
f(a,p)\ge\exp\left(c\,\frac{(\log p)^2}{\log\log p}\right)
```

for an absolute $`c>0`$. In particular $`f(1,p)`$ exceeds every fixed power of $`p`$ for sufficiently large primes.

### Fix the prime and vary the start

For each sufficiently large prime, let $`b_p`$ be the Haar probability that a p-adic parameter admits exact cancellation in the normalized series. There are multipliers $`A_p`$ growing faster than any fixed power of $`p`$ such that

```math
\lim_{Y\to\infty}\frac1Y\#\{1\le a\le Y:g_p(a)\ge\lfloor A_p\log_p Y\rfloor\}=b_p,
\qquad 1-b_p=p^{-1+o(1)}.
```

The [density theorem](integer-levels.md) gives the same limit with $`a`$ in place of $`Y`$ in the logarithm. This is the largest possible limiting proportion for any threshold tending to infinity.

## How the estimates work

The [short-product theorem](hankel.md) uses integer Hankel determinants to control consecutive products that stay close to zero modulo $`q`$. Fourier inversion then shows that any sufficiently long run of units with consecutive integer ratios covers all residues by subset sums. The length required is $`q^{o(1)}`$. Applied to factorials between multiples of a prime, this supplies a growing number of digits at each jump in valuation.

For the second theorem the [tail argument](tail-estimate.md) averages over the starting parameter. It keeps the Fourier sum of the remaining tail after imposing congruences on a prefix. Repeating the estimate gives enough decay to pass to ordinary integers at a precision much larger than their number of digits. The argument uses earlier work of [Durfee and Branch](sources.md).

## What stays open

Is $`f(a,p)=\infty`$ for even one fixed pair of positive integer $`a`$ and prime $`p`$? This is equivalent to the existence of an infinite increasing sequence beginning at $`a`$ whose factorial partial sums tend to zero at $`p`$. Indeed, if every finite precision is attainable, choose a converging subsequence of the binary words as precision increases. Every fixed congruence depends on only finitely many positions. The limiting word cannot have finite support since a positive integer sum cannot vanish at every precision. The converse follows by truncation.

The first theorem lets the prime grow. The second lets the starting integer grow. Neither gives a single pair with unbounded gain.
