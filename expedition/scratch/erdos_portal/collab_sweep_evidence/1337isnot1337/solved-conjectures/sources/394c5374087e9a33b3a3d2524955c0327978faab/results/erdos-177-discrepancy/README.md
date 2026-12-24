# One coloring for every common difference

[Issue 1346](https://github.com/1337isnot1337/solved-conjectures/issues/1346) · [Sources and scope](SOURCES.md) · [Entropy proof](ENTROPY.md) · [Finite estimates](FINITE.md) · [Fixed step](FIXED-STEP.md) · [Orthogonality](ORTHOGONALITY.md)

**Partial result.** The square-root endpoint of [Erdős problem 177](https://www.erdosproblems.com/177) remains open here. The entropy theorem determines when the discrepancy bound allows exponentially many colorings, up to a constant factor in the bound. A single coloring could still exist when the entropy is zero.

Write `D(d)` for the supremum of the absolute sum of the signs over finite arithmetic progressions with common difference `d`. The coloring is fixed before the progression is chosen. Even at difference one, there is no bound on the length. For which nondecreasing functions `g` can one have `D(d) ≤ C g(d)` simultaneously for every `d`?

- [Roth](https://doi.org/10.4064/aa-9-3-257-260) gives the necessary square-root order for a nondecreasing bound.
- [Korsky, Theorem 1.1](https://hexagonmath.org/pdf/2612.00414v1) suffices for existence when the sum of the reciprocal squares of `g` converges. This settles the infimum of the power exponents.
- **Entropy threshold.** The same series criterion is necessary and sufficient for positive entropy for some finite `C`. In the divergent case every stationary law on the colorings has singular coordinate spectrum. In the convergent case [the packing argument](ENTROPY.md#many-signings-in-the-convergent-case) first gives exponential families of separated finite words and then positive entropy for the infinite system.
- **Quantitative bound.** Under the square-root constraint, [one Fourier subspace](FINITE.md) captures any fixed fraction below one of the squared norm of every admissible word of length `N`. Its dimension is bounded by a power of `N` strictly below one. In particular, the number of words is at most

```math
\exp\left(O_C\left(N\frac{(\log\log N)^2}{\log N}\right)\right).
```

- **Finite automata.** Every [automatic sign sequence](FIXED-STEP.md) has square-root or larger fluctuations in the length along some single fixed progression. Even if the allowed bound depends arbitrarily on the common difference, this rules out automatic sequences. Under the square-root bound on the difference, an admissible word's agreement rate with any fixed automatic sign sequence must approach one half [uniformly over shifts](ORTHOGONALITY.md).

For example, `g(d) = √(d log(2d))` already forces zero entropy. Replacing the logarithm by its power `1 + ε` allows positive entropy for every positive `ε`. The theorem deals with uniform bounds on all progressions, including those with very large starting point.

**Status.** Written partial theorems prepared with OpenAI Codex for Cinna Davis's collection. The proof uses the finite signing argument in Samuel Korsky's December 3 preprint. The entropy dichotomy, finite estimate and automatic-sequence obstructions are the contributions proposed here. The [author checks](CHECKS.md) include an [exact finite verifier](verify.py). There is no Lean formalization or independent review. No external acceptance is claimed.

<details>
<summary>Citation and sources</summary>

If you use these results, please credit the authors of the [original sources](SOURCES.md), cite [Cinna Davis](https://itsdavis.com/) and link to the [collection](https://github.com/1337isnot1337/solved-conjectures/) and the specific proof or verification record used. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
