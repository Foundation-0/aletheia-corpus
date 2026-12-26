# Erdős–Graham’s integer cutoffs for forbidden subset sums

**Written proof · No Lean verification · No independent review**

[Integer cutoffs](PROOF.md) · [Inverse range and limit sets](RANGE.md) · [Two windows and a gap](GAPS.md) · [The sixth band](SIX.md) · [The fifth band](FIVE.md) · [The fourth band](FOUR.md) · [Small nondivisors](THREE.md) · [Through two sevenths](MIDDLE.md) · [Through one third](TRANSITIONS.md) · [Sources and verification](REVIEW.md) · [Finite checks](check.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1412)

How many positive integers strictly below $t/k$ can one select without any subset summing to $t$? [Erdős and Graham](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=55) asked this on printed page 59 of their 1980 book. The following answer is exact for each fixed positive **integer** $k$ and all sufficiently large positive integers $t$.

Let $`N=\lceil t/k\rceil-1`$ and let $q$ be the smallest positive integer that does not divide $t$. For $k=1$ the maximum is $`\lfloor t/2\rfloor`$. For $k\ge2$ it is

```math
\begin{cases}
\lfloor N/q\rfloor+q-2 & q\le k,
\\ N-\left\lfloor(t-\binom{k+1}2)/(k+1)\right\rfloor+k-1 & q>k.
\end{cases}
```

For example, with $k=3$, use the even numbers if $t$ is odd. If $t$ is even and indivisible by three, take the multiples of three and one term of residue $-t$ modulo three. When six divides $t$, take $1,2$ together with all integers from $`\lfloor(t-6)/4\rfloor+1`$ through $N$.

The first case $q\le k$ uses the [earlier uniform theorem](https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md). The new argument addresses the obstruction when **every** integer through $k$ divides $t$. It also handles inclusive integer cutoffs and neighborhoods of all ratios $t/N=k\ge2$. For instance, the eventual maximum among the first $N$ positive integers avoiding a sum of $2N$ is $`\lceil N/3\rceil+1`$.

## Why the arithmetic matters

Even fixing $q$ does not always force convergence. For fixed $c$ sufficiently close to but above $1/3$, select from the first $`\lfloor ct\rfloor`$ positive integers. On the class $t\equiv6\bmod12$ we always have $q=4$. Yet the maximum divided by $t$ tends to $c/4$ along multiples of five and to the larger value $`(2c-1/4)/5`$ on the rest of that class. This answers the general convergence question in [Matijasevick, Problem 9.1](https://arxiv.org/pdf/2611.17205v1#page=15) negatively.

## Optimal range in the inverse theorem

[The companion proof](RANGE.md) answers [Matijasevick, Problem 9.2](https://arxiv.org/pdf/2611.17205v1#page=15). If $p$ is the smallest prime at least the prime power $q$, then the optimal range constant is

```math
\theta_q=\max\{q-2+1/q,\ (p-1)(2-p/q)\}.
```

For instance, this gives $25/4$ for $q=8$ and $70/9$ for $q=9$. [The gap argument](GAPS.md), [the sixth band](SIX.md), [the fifth band](FIVE.md) and [the fourth band](FOUR.md) determine all subsequential limits for $`0<c\le1/4`$ and $`3/4\le c<1`$. At $c=7/30$ the maximum divided by $t$ has exactly three limits even with $q(t)=8$ fixed. They are $2/55$, $9/260$ and $1/30$, according to divisibility by eleven and thirteen. The [two-window](gaps.py), [sixth-band](six.py), [fifth-band](five.py) and [fourth-band](four.py) checks use exact arithmetic, including the [interval certificate](four-windows.cpp).

[Small nondivisors in the third band](THREE.md) gives the limit on each class $q(t)=5,7$ throughout $`1/4\le c\le1/3`$ and determines **all** limits on $[1/4,31/120]$, $[19/60,1/3]$ and the reflected intervals. Its [certificate](three.py) uses exact fractions.

[The first middle crossing](MIDDLE.md) extends the complete lists to $`0<c\le2/7`$ and $`5/7\le c<1`$. In $[1/4,2/7]$ all multiples of 420 give the same limit $\max(1/20,c-13/56)$. The proof includes the residue reduction for two more crossings. See the [residue checks](middle.py), [exact solver](linear.py) and [interval checks](middle-windows.py).

[The next two crossings](TRANSITIONS.md) complete the lists for $`0<c\le1/3`$ and $`2/3\le c<1`$. At $c=67/220$ even targets with least nondivisor eight can give three different limits, namely $34/605$, $79/1430$ and $3/55$, depending on divisibility by eleven and thirteen. See the [exact arithmetic checks](transitions.py) and [interval checks](transitions.cpp).

The results supply no effective starting threshold. The [general real-cutoff problem](https://www.erdosproblems.com/361) and a classification of all limit sets are outside this result.

## Credit

OpenAI Codex developed this argument for Cinna Davis’s project. The [source record](REVIEW.md) credits the earlier results, constructions and methods used here. If you use this work, please credit its authors and cite both [Cinna Davis’s project](https://itsdavis.com/) and the [integer-cutoff proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/PROOF.md), [range proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/RANGE.md), [gap proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/GAPS.md), [sixth-band proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/SIX.md), [fifth-band proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/FIVE.md), [fourth-band proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/FOUR.md), [small-nondivisor proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/THREE.md), [middle proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/MIDDLE.md) or [proof through one third](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361-critical/TRANSITIONS.md) you used. For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
