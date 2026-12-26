# Consecutive governors and Erdős’s binomial divisibility problems

**Partial result on [Erdős 727](https://www.erdosproblems.com/727) and [Erdős 396](https://www.erdosproblems.com/396).** Both problems remain open for arbitrary lengths.

Call $`m`$ a *governor* if it divides $`B(m)=\binom{2m}m`$. How often are two consecutive integers both governors?

[The density theorem](pair-density.md) gives positive lower natural density. More precisely, for a positive proportion of starting points $`n`$ all four conditions hold at once.

```math
n+1\mid B(n+1), \qquad n+2\mid B(n+2),
\qquad ((n+2)!)^2\mid(2n)!,\qquad
(n+1)(n+2)\mid B(n+2).
```

The proof gives a lower bound $`\rho(5)^2/4`$ for logarithmic averages on all windows whose endpoint ratio tends to infinity. It also gives positive lower ordinary density without an explicit ordinary-density constant. Earlier quadratic constructions addressed infinitude at lengths two and three.

[The affine extension](affine-powers.md) allows any two nonproportional integer linear polynomials with positive slopes. Any fixed power of their product divides the middle binomial coefficients at any prescribed finite list of positive-slope integer affine arguments on a set of positive lower density. For example, for every fixed positive integer $`r`$,

```math
n^r(n+1)^r\mid\binom{2n}{n}
```

holds for a positive lower density of $`n`$.

## Longer runs

The [relative estimate](relative-carries.md) handles any fixed length $`k`$. Suppose each of the $`k`$ consecutive integers has every prime factor at most its own $`L`$-th root. On logarithmic windows whose endpoint ratio tends to infinity, the weight of simultaneous successes is at least

```math
\left(1-k(L+1)2^{1-L}\right)
\times \text{weight of these smooth blocks} - o(1),
```

where all weights are normalized by the total window weight. For instance the coefficient for three integers and sixth roots is $`11/32`$. Proving that the smooth blocks occupy positive weight on some such windows would suffice when the coefficient is positive. This remains open in general.

## The argument

A pair of smooth integers can still have the wrong base-prime digits. The proof averages a digit test at one integer over its small prime divisors. This changes the other integer into a linear expression with a prime slope. A fourth moment estimate then controls the interaction of the two tests.

- The [elementary carry estimates](dilation-transfer.md) give a conditional theorem for any fixed length.
- The [mixed moments at distinct prime slopes](stable-slopes.md) and the [ergodic roots lemma](prime-roots.md) supply the input needed to make the [two-site proof](pair-density.md) unconditional.
- For longer runs the [progression comparison](progression-roots.md) and [grouped moments](grouped-slopes.md) remove the additional independence assumption in the earlier transfer. See the [audit and residue checks](group-audit.md).
- The [source comparison](pair-sources.md) distinguishes the density conclusion from earlier existence results. The [proof audit](pair-checks.md) records the order of limits, the treatment of exceptional primes and the finite checks.

## Verification

Written proofs by OpenAI Codex for Cinna Davis's collection. No Lean formalization. No independent mathematical review. The [finite verifier](verify-transfer.py) checks the local arithmetic and substitutions.

<details>
<summary>Citation and sources</summary>

If you use these results, please credit the authors and cite [Cinna Davis's site](https://itsdavis.com/), [this result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-727-governor-pairs), the specific proof you used and its [original sources](pair-sources.md). For author context, Cinna Davis is on [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337).

</details>
