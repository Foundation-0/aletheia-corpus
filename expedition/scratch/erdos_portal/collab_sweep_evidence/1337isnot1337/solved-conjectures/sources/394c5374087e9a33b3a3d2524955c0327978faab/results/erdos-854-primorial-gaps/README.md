# Erdős’s primorial gap problem

[Research issue #1351](https://github.com/1337isnot1337/solved-conjectures/issues/1351) · [Erdős problem 854](https://www.erdosproblems.com/854) · [Source and status check](sources.md)

**Partial results on an open problem.** The question comparing the number of lengths with the true maximum at every sufficiently large primorial is open in this work. There is no Lean formalization of these results. The arguments have a [self-audit](audit.md) and [finite checks](check.py). There has been no independent mathematical review.

Write $`P_k=\prod_{i=1}^k p_i`$, where $`p_i`$ is prime number $`i`$. Take consecutive differences of the increasing list of integers in $`[1,P_k)`$ coprime to $`P_k`$. Let $`D_k`$ be the set of these differences, $`M_k=\max D_k`$, and $`f_k`$ the first positive even integer missing from $`D_k`$. We work with $`k\ge3`$. Erdős asked for estimates for $`f_k`$ and whether $`|D_k|\gg M_k`$.

The original density argument and initial interval bound come from the [11 December research package](https://github.com/1337isnot1337/solved-conjectures/tree/13e8bfeb08624aa2610321317efc3f08791d3fd0/research/erdos-854-primorial-gaps). The [same-index estimate](https://github.com/1337isnot1337/solved-conjectures/blob/6a8636188c1b27cf8d6b0437ef028cee5a986c77/research/erdos-854-primorial-gaps/same-level.md) and [shorter transfer](short-transfer.md) are separate 12 December continuations by OpenAI Codex and Cinna Davis.

## Density-one theorem

For each fixed $`\delta>0`$ and $`0\lt\rho\lt1/4`$, all but $`O_{\delta,\rho}(K/((\log K)^{3/4-\rho}\log\log K))`$ indices $`k\in[K,2K]`$ satisfy

```math
2|D_k|\ge (1-\delta)M_k.
```

In particular $`2|D_k|/M_k`$ tends to 1 in natural density. The exceptional set may depend on $`\delta`$. The [shorter transfer](short-transfer.md) uses a [sampling argument](sampling.md) on missing differences. It improves the [earlier exponent](density.md) by a quarter, using the [translated Fourier estimate](fourier.md) and [boundary estimates for the linear sieve](rosser.md) at a higher cutoff. The [earlier difference theorem](almost-all.md) explains the starting point. The estimates are uniform in the classes being sieved.

## A long initial interval at every large index

For $`p=p_k`$ and absolute $`c>0`$, every even length from 2 through

```math
c p \log p\,/\log_3 p
```

occurs at $`P_k`$ for large $`k`$. Here $`\log_j`$ means iterated natural logarithm. In particular

```math
f_k\gg k(\log k)^2\,/\log_3 k.
```

The [proof](transfer.md#prescribed-lengths) transfers the [August 2026 tilted residue-class covering bound, (1.2)](https://github.com/DottedCalculator/ai-math/blob/main/Erdos_4_GPT_5.6_Sol.pdf#page=3) to **every prescribed even length** in a constant fraction of that range. This does not give an upper bound for $`M_k`$.

## Using the actual maximum at the same index

The [same-level transfer](same-level.md) uses short gaps at smaller primorials to find a common interval where many of the original primes can be reassigned. It gives an additional lower bound depending on $`G=(M_k-1)/p_k`$,

```math
f_k\gg p_k(\log G)\log_2 G/\log_4 G.
```

For example, this improves the previous pointwise bound along any subsequence with $`M_k\ge p_k^{1+\delta}`$ for fixed $`\delta>0`$. The existence of such a subsequence is unknown here. The same note gives a necessary condition on the private hits of covering classes in a putative counterexample. Run `python3 check_spares.py` for its [finite checks](check_spares.py).

## Comparing two levels

The [elementary transfer step](transfer.md) starts with an arbitrary covered interval of length $`N`$, which can be as long as $`M_j-1`$ at level $`j`$. The quantity $`r`$ counts the additional primes allowed. Each row gives a sufficient size of $`r`$, with rounding up and a sufficiently large constant $`C`$. Constants can depend on the fixed exponent.

| Conclusion at level $`j+r`$ | Sufficient $`r`$ |
| --- | --- |
| Every even length up to $`N/2`$ | $`C N^{1-a}/\log N`$ for fixed $`0\lt a\lt 1/\beta_2`$, with $`\beta_2`$ the dimension-two lower sifting limit |
| At least $`cN`$ distinct lengths | $`C N^{1-a}/\log N`$ for fixed $`0\lt a\lt 1/2`$ |
| At least $`cN(\log\log N)^2/((\log N)^2\log\log\log N)`$ distinct lengths | $`C\sqrt N/(\log N)^2`$ |
| All but $`o(N)`$ even lengths through $`N`$ | $`C\sqrt N/(\log N)^{3/4-\rho}`$ for fixed $`0\lt\rho\lt1/4`$ |

The third row uses [OpenAI, Theorem 1.2](https://github.com/openai/math/blob/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf). The first two use classical sieves. The [fourth row](short-transfer.md) gives the density-one theorem above. The third row has a smaller cost in primes and gives [a smaller exceptional set for a weaker comparison, and equality of growth exponents](consequences.md).

[Exact finite check](check.py) exercises assignment, deletion, repair, and passage back to internal gaps. It also checks signs and complete-period means for finite lower sieves. It does not test the analytic estimates or their asymptotic thresholds.

Run `python3 check_sampling.py` for the new short-shift examples and upper sieve checks. The [audit](audit.md) explains their scope.
