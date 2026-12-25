# Lehmer and Lehmer’s problem on consecutive power residues

**Partial result on [Erdős #436](https://www.erdosproblems.com/436).** Written proofs by OpenAI Codex for Cinna Davis’s collection. No Lean formalization. No independent mathematical review. [Author's checks](dec-review.md) · [Sources and priority](dec-sources.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1144) · [Research package](https://github.com/1337isnot1337/solved-conjectures/tree/8cc27d68677f3d101dde3cf63bbcadfd67fccef2/research/erdos-436-power-residue-triples)

How far must one search modulo a large prime $`p`$ before finding three consecutive nonzero $`k`$th powers? Write $`r(k,3,p)`$ for the least starting integer, with value $`\infty`$ if there is no run. Lehmer and Lehmer asked about the largest possible delay as the prime grows. On 21 December 2026, after the results below were published here, [Alexander J. D. Russell registered a Lean proof](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000112&version=1) that $`\limsup_{p\to\infty} r(k,3,p)`$ is finite for every odd $`k\ge3`$. How it grows with $`k`$ remains open. The [research note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-436-power-residue-triples/README.md) lists the work it builds on.

## Exceptional primes

Fix an odd **prime exponent** $`k`$. Among primes $`p`$ in any fixed reduced arithmetic progression, the relative natural density $`D(X)`$ of those with $`r(k,3,p)>X`$ exists. For every $`\varepsilon>0`$ and all sufficiently large $`X`$,

```math
D(X)\le \exp(-X^{1-\varepsilon}).
```

For the density among all primes there is a dichotomy. Either the first run is uniformly bounded for all sufficiently large primes, or $`D(X)>0`$ at every cutoff and

```math
\lim_{X\to\infty}\frac{\log\log(1/D(X))}{\log X}=1.
```

The [proof](dec-density.md) works with an arbitrary assignment of labels to the small primes. If there is an extension with no run, it supplies many possible starts whose first label is one and whose next two entries have large prime factors. Selecting disjoint sets of large primes and resampling their labels gives independent chances of a run. The argument also accounts for the first label changing on resampling. Chebotarev transfers the resulting count to prime density with the cutoff fixed.

## Correlations of multiplicative functions

The [analytic theorem](dec-entropy.md) gives a criterion at every order. Let $`u_1,\ldots,u_r`$ be multiplicative functions bounded by one in modulus, let $`G=\prod_i u_i`$ and fix integer shifts $`h_i`$. If

```math
\sum_p \frac{1-\mathop{\mathrm{Re}}(G(p)\overline{\chi(p)})}{p}=\infty
```

for every Dirichlet character $`\chi`$, the logarithmic mean of $`\prod_i u_i(n+h_i)`$ tends to zero on every sequence of intervals of diverging logarithmic length. The proof also treats moving inputs and factors stable under fixed prime dilations, as needed in the density argument.

For [ordinary means up to a cutoff](dec-scales.md), impose the divergence condition with $`\chi(p)p^{\mathrm it}`$ in place of $`\chi(p)`$ for every fixed real $`t`$. At each positive error threshold the exceptional cutoffs have logarithmic Banach density zero. In particular this holds for every odd number of copies of a real multiplicative function at infinite distance from every real character.

The product condition allows arbitrarily slow divergence of the distance. It does not control products identically one. Such products occur in the unresolved three-point correlations for the original run problem.
