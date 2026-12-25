# Uniform local limit, sources and checks

[Proof](PROOF.md) · [Tracking issue #1705](https://github.com/1337isnot1337/solved-conjectures/issues/1705)

## Source and interpretation

S. C. Billey, M. Konvalinka and J. P. Swanson, *Asymptotic normality of the major index on standard tableaux*, [arXiv:1905.00975v1, Conjecture 8.5, pp. 25–26](https://arxiv.org/pdf/1905.00975#page=25), posted 2 May 2019. See [the author copy, p. 24](https://users.fmf.uni-lj.si/konvalinka/syt_maj.pdf#page=24) and [the journal record](https://doi.org/10.1016/j.aam.2019.101972), *Advances in Applied Mathematics* 113 (2020), 101972. I read both author versions and checked journal metadata. Direct access to the publisher PDF was unavailable.

The source compares an individual integer probability with the value of the Gaussian density of the same mean and variance. Its $`\sigma_\lambda`$ denotes the standard deviation and $`\mathop{\mathrm{aft}}(\lambda)`$ counts cells off a longest row or column. The uniform big-O estimate is the conjecture. The following paragraph describes a numerical constant $`1/9`$ tested under additional restrictions. The argument here does not establish that particular constant. For a row or column the statistic is deterministic, so the density formulation is meaningful exactly in the other cases.

## Audit of the proof

1. The shape remains fixed when sampling tableaux. After shifting by the minimum degree, the distribution is unchanged by transposition since the multiset of hooks is unchanged. The shift is integral. The centered characteristic function may change sign after a full turn, but the integrand for coefficient extraction is periodic.
2. Removing a longest row cancels all but $`m`$ factors on each side of the quotient. That count is necessary for the small-arc error when $`m/n\to0`$. The fourth-order remainder in the log gives an integrated error of order $`1/(nm^{3/2})`$, because the interval carrying the Gaussian has width of order $`1/(n\sqrt m)`$.
3. The displacement is in the direction that makes the phase factor at most one for the lower half of the support. The proof retains the cost from the change in the real normalization and both vertical connectors. The hook quotient is a polynomial. Moving past the apparent singularities of its product representation is legitimate.
4. The comparison in [the first-row argument](ROWS.md) is with the **normalized modulus** on the displaced circle. For a row of nontrivial limiting proportion the weight parameter in the subset model can be chosen with all success probabilities uniformly bounded away from zero and one. The estimate for a row of limiting proportion one uses neither this assertion nor an absorption of $`\log n`$ into $`m`$. Instead it keeps the arc width by integrating the power bound, and on the last arc it uses $`m\log(n/m)\gg m+\log n`$ with ratio tending to infinity.
5. If all hooks are $`o(n)`$, there need not be many hooks of length one. The [hook and content argument](HOOKS.md) uses full rows and columns of consecutive contents, without any multiplicity hypothesis. The Laurent identity is proved in the text. For related multiset identities see [R. P. Stanley, Lemma 4.1](https://math.mit.edu/~rstan/papers/hooks.pdf).
6. The constants in the exponent for the translated arcs are positive independently of small fixed $`T`$, on the chosen subsequence. The index where the bound starts may depend on $`T`$. This is sufficient since $`T`$ is fixed after the limiting row proportion is selected. A sequence of unbounded scaled errors tending to infinity would still do so on every such subsequence.

## Exact checks

Run `python3 check_local.py` from this directory with Python 3.12. The [script](check_local.py) uses only the standard library. It checks Laurent coefficients including the constant term, cancellation after removing a longest row, the bound on exchanges of exponents, and the degree and variance bounds (the variance lower bound from size 16). It also evaluates the subset polynomial recurrence and Gaussian binomial formula at an integer base larger than the number of subsets.

On 12 December 2026 UTC, Python 3.12.3 passed these checks for all 9,295 nonempty shapes of size at most 25 and for 324 subset polynomials through size 24. These are checks on the algebra. The proof uses no computed cutoff. The [direct tableau check](https://github.com/1337isnot1337/solved-conjectures/blob/4299ea4f700ac03abe90d1ebba55b4e41779eb52/research/bks-tableau-log-concavity/check_shapes.py) for the related log-concavity question already checks the hook formula against enumeration through size 11.

## Earlier work and distinctions

The [bounded prior-work search in #1705](https://github.com/1337isnot1337/solved-conjectures/issues/1705) found no earlier resolution. I used the authors’ publication pages, 14 Semantic Scholar citation records for the paper, three for the FPSAC summary, nine for the cyclotomic paper and other listed sources. OpenAlex citation retrieval and some additional searches were rate-limited. The search cannot rule out an unindexed argument.

- The source gives the central limit theorem and cumulant bounds. The present calculation recovers the required variance comparison and controls the integral outside a neighborhood of zero.
- [Swanson’s modular result](https://arxiv.org/abs/1701.04963) estimates masses of residue classes. See also [Billey’s discussion of the two questions](https://sites.math.washington.edu/~billey/talks/michigan.pdf).
- [Méliot and Nikeghbali](https://arxiv.org/abs/2210.13022) obtain mod-$`\phi`$ convergence and deviation estimates for converging shapes. The [cyclotomic survey](https://arxiv.org/abs/2305.07620), [fourth moment bounds](https://arxiv.org/abs/2401.09418) and [general mod-$`\phi`$ work](https://arxiv.org/abs/2608.14143) concern wider classes and distributional limits. I found no uniform mass estimate of the required order there.
- [Analytic q-inequalities and a proof of Bergeron’s conjecture](https://hexagonmath.org/2610.00579v1) includes local estimates for Gaussian binomials. The present argument needs estimates for a general hook quotient.
- [The proposed proof of Conjecture 8.4](https://github.com/1337isnot1337/solved-conjectures/blob/4299ea4f700ac03abe90d1ebba55b4e41779eb52/research/bks-tableau-log-concavity/PROOF.md) also moves the outer arcs of a Fourier integral. The short-hook multiplicities assumed there for typical shapes can fail for the arbitrary fixed shapes here. Conversely (1) is insufficient to compare consecutive coefficients in the far tails.

OpenAI Codex developed the argument and performed the checks for Cinna Davis’s project. Author checks only. No independent mathematical review. The shared Lean package does not cover this result. The [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) is recorded separately.
