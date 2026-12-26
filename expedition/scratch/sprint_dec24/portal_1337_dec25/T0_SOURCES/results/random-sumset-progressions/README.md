# The longest arithmetic progression in a random sumset

**Proposed solution to the all-density question of Alon and Pham.** No independent review or external refereeing. The shared Lean package does not cover this result. [Issue 1416](https://github.com/1337isnot1337/solved-conjectures/issues/1416) · [Sources and related work](SOURCES.md) · [Checks](AUDIT.md)

At the end of [*Random Cayley graphs and random sumsets*, §5, p. 17](https://arxiv.org/pdf/2509.02561v1#page=17), Alon and Pham ask for the typical length of the longest progression in $A+A$ at **every** inclusion probability, preferably to relative error tending to zero. They use the group of prime order. A deterministic relative estimate cannot hold for all probabilities, since at some thresholds even two different **positive** lengths have nonvanishing probability. We give the threshold laws there and the relative asymptotic throughout the range of growing lengths.

Let $N$ tend to infinity through odd primes. Include each element of $\mathbb F_N$ independently with probability $q=q(N)$. Let $M$ be the largest length of a progression of distinct elements contained in $A+A$, with $M=0$ for the empty set. Repeated summands are allowed. All logarithms are natural. Write

```math
 \delta=(1-q)(1-q^2)^{(N-1)/2},\qquad b=1-\delta,\qquad H=N\delta .
```

Here $\delta$ is the probability that a given point is missing, $b$ its probability of being covered and $H$ the expected number of missing points.

## Answer

**Fixed lengths.** For each fixed $k\ge4$, put $c=qN^{1/2+1/k}$. Uniformly in $q$,

```math
 \Pr(M\lt k)=
 \exp\left(-\frac{c^{2k}}{2^{k+1}}-\mathbf1_{k=4}\frac{2c^4}{3}\right)+o(1).
```

The possibilities below three are determined exactly by the input count. An empty input gives zero, a singleton gives one and every larger input gives at least three. In particular at $q=N^{-3/4}$ the lengths three and four both have probabilities bounded away from zero, and together carry probability tending to one. The second term for $k=4$ comes from four-cycle supports and supports on which one element is the mean of three others. See the [fixed-length proof](FIXED-LENGTH.md). Uniformity follows by taking subsequences on which $c$ has a limit in the extended nonnegative reals.

**Growing lengths.** Exactly when $b=N^{-o(1)}$, meaning $-\log b=o(\log N)$, the length tends to infinity in probability. In that regime define $\kappa=-\log b$ and

```math
 B=
 \begin{cases}
  N,& H\le1,
  \\ N\left(1-\exp\left(-\dfrac{\log((N-1)H/2)}{N\kappa}\right)\right),& H>1 .
 \end{cases}
 \qquad
 \frac{M}{B}\ \xrightarrow{\Pr}\ 1 .
```

For instance, when $H$ is a fixed positive multiple of $\log N$, the longest progression covers a positive limiting fraction of the entire group. When $H$ grows faster than $(\log N)^2$, the following sharper formula applies uniformly to integer $1\le k\le N$ in the growing-length regime,

```math
 \Pr(M\lt k)=
 \exp\left(-\tfrac12 N(N-1)\delta b^k\right)+o(1).
```

**Fluctuations near coverage.** Suppose $H\to\infty$ and $H=N^{o(1)}$. Put $m=N-|A+A|$ and $T=\log(N/(N-M))$. With probability tending to one $m\ge2$, and

```math
 \left(\frac{m-H}{\sqrt H},
       \ (m-1)T-\log((N-1)m/2)\right)
 \ \Longrightarrow\ (Z,G),
```

where $Z$ is standard normal, $G$ is standard Gumbel with distribution function $x\mapsto\exp(-e^{-x})$, and they are independent. Define the second coordinate arbitrarily when $m\lt2$. Replacing $m$ by $H$ in that coordinate changes its limit to $G-Z/\sqrt h$ when $H\sim h(\log N)^2$ for fixed $h>0$. For still smaller diverging $H$ with $H=o((\log N)^2)$ the Gaussian fluctuation dominates after scaling. For $H$ tending to a positive finite limit the missing count has a Poisson limit and, conditional on any fixed count of at least three, the rescaled deficit has a shortest-vector limit. If $H\to0$ the whole group is covered with high probability.

## How the regimes fit together

1. If $b\ge N^{-o(1)}$, then $q\ge N^{-1/2-o(1)}$ by $b\le q+Nq^2/2$. The fixed-length bounds give $M\to\infty$ in probability. Conversely if $b\le N^{-\epsilon}$ along a subsequence for some $\epsilon>0$, then $b\ge1-\exp(-(N-1)q^2/2)$ gives $q=O(N^{-(1+\epsilon)/2})$ there. Any fixed $k>2/\epsilon$ with $k\ge4$ gives a high-probability upper bound. These conclusions also describe oscillating probabilities by subsequences.
2. Assume now $b=N^{-o(1)}$. Write $c_H=\log((N-1)H/2)$ when $H>0$. If $H\ge N^\eta$ for some fixed $\eta>0$, we have $q=N^{-1/2+o(1)}$ by the formula for $\delta$. The [run-count argument](RUNS.md) proves the sharper formula. Applying it at the integers on either side of $(1\pm\epsilon)c_H/\kappa$ gives $M\sim c_H/\kappa$ in probability, since $\kappa=o(\log N)$ and $c_H\asymp\log N$. This is equivalent to the stated $B$ because $N\kappa\ge H$.
3. If $H\to\infty$ with $H=N^{o(1)}$, [transfer to a uniform missing set](OCCUPANCY.md) and the [gap law for every growing subpolynomial count](RANDOM-HOLES.md) give the [joint law and asymptotics](TRANSITION.md). Here $N\kappa\sim H$, so the latter give the same $B$. The transition proof also gives the sharper integer formula when $H/(\log N)^2\to\infty$.
4. A positive finite limit of $H$ gives $M/N\to1$ by [the fixed-count analysis](TRANSITION.md), and $B/N\to1$. For $H\to0$ use Markov's inequality. These cases suffice by subsequence extraction, first for $H$ and then for $\log H/\log N$ when $H$ grows. No regularity of $q(N)$ is required.

**Scope and credit.** The result concerns prime cyclic groups. It does not address all densities in the integer-interval counterpart. [Talia’s November 2026 manuscript](https://projectdiderot.com/papers/5d057251-728d-4e8b-924e-f2970a01c19d) already treats the fixed square-root and logarithmic scales, and its supplement treats broader ranges. Its finite expansion and run analysis are important inputs. The new parts here include the fixed-length laws, the conditional limit for arbitrarily slowly growing numbers of holes, the resulting change in fluctuation law and the assembly at all probabilities. See the [prior-work comparison](SOURCES.md).

## External Lean proof of the mission goal

[Fixed-length progression thresholds in random sumsets](../../integrations/prove2me/missions/random-sumset-progressions/goal.lean) · [Lean proof](../../integrations/mission-proofs/fixed_lengths.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers the fixed-length law above for each $`k\ge4`$ as $`N`$ tends to infinity through the primes: the probability that the sumset of a random subset has no $`k`$-term progression differs from the displayed formula by $`o(1)`$, uniformly in the density. It gives no rate. The growing lengths, the fluctuations near coverage and the full all-density question of Alon and Pham are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
