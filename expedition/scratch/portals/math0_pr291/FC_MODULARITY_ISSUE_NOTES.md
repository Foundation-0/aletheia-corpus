# Issue draft — raw Weierstrass point counts in the modularity statement depend on the equation

Local review notes. The width-one error is already covered by open PRs [#10567](https://github.com/google-deepmind/formal-conjectures/pull/10567) and [#5519](https://github.com/google-deepmind/formal-conjectures/pull/5519). The latter already contains a Lean refutation and its review discussion identifies denominator primes. Any eventual issue should concentrate on the arithmetic definition and its relation to Mathlib's L-function, and refer to the existing width-one work.

The repository follows Mathlib's [AI usage conventions](https://mathlib.org/contribute/index.html). This is AI-assisted review material. The submitter should write the visible issue in their own words, with any retained AI-generated material marked and collapsed by default. Suggested labels are `misformalization`, `wikipedia`, and `ams-11: Number theory`.

---

<details>
<summary>AI-assisted technical draft for review</summary>

## Statement under review

[ModularityConjecture.lean at e688457d](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ModularityConjecture.lean) uses the level $N$ as the first argument to `UpperHalfPlane.qExpansion` at [lines 45–49](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ModularityConjecture.lean#L45-L49). This parameter determines the period of the Fourier expansion at infinity. The group $\Gamma_0(N)$ has strict width one there (`strictWidthInfty_Gamma0`).

For $N>1$, writing $q_N=e^{2\pi i\tau/N}$ gives $q_N^N=e^{2\pi i\tau}$. The width-$N$ expansion is the width-one expansion with its coefficients supported on multiples of $N$. Uniqueness of the q-expansion forces its coefficient at index one to be zero. For $N=1$, the weight-two cusp-form space for $\mathrm{SL}_2(\mathbb Z)$ is zero. Both cases contradict `a_[1]f = 1` in [lines 76–81](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ModularityConjecture.lean#L76-L81). Therefore the existential proposition at [lines 83–86](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ModularityConjecture.lean#L83-L86) is false for every elliptic curve over $\mathbb Q$. The existing PRs address this obstruction with `qExpansion 1`.

## Arithmetic coefficient

There is a related issue with the comparison at line 86. At [lines 51–72](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ModularityConjecture.lean#L51-L72), `ratRed` reduces each raw rational coefficient by multiplying its numerator by the inverse of its denominator in `ZMod p`. If $p$ divides the denominator, the expression returns zero. Even with integral coefficients, a nonminimal equation can have singular reduction at a prime of good reduction of the elliptic curve itself.

For the rational curve $E: y^2+y=x^3-x$ of discriminant $37$, the two pure variable changes with scale $u=p$ and $u=p^{-1}$ yield the same elliptic curve up to rational isomorphism. Direct point counts using the upstream `E.ap` give

| $p$ | `E.ap p` | scale $u=p$ | scale $u=p^{-1}$ |
| --- | ---: | ---: | ---: |
| 2 | −2 | 0 | 0 |
| 3 | −3 | 0 | 0 |

The original equation has nonsingular reduction at both primes. The rational scaling introduces denominators in one direction and a nonminimal integral model in the other. These examples show why an integrality hypothesis alone is insufficient. At a prime where the given equation is integral and nonsingular, the original affine count correctly equals $p+1-\#E(\mathbb F_p)$, since the omitted point at infinity contributes one.

Since the level `N` in the current statement is existentially quantified, enlarging it and using a suitable eigenform can exclude finitely many exceptional primes of the raw equation. The rescaling example establishes model dependence of the raw coefficient API. The width error yields the universal refutation of the current proposition. The explanation at lines 28–30 and 51–52 should reflect the distinction between bad reduction of the curve and bad reduction of the chosen equation.

Mathlib already defines `WeierstrassCurve.LFunction : ArithmeticFunction ℤ`, using local minimal models via `localPolynomial`, `localPowerSeries` and `localEulerFactor`. Its coefficient `E.LFunction p` is the natural arithmetic quantity for comparison with the modular form. This avoids imposing integrality on the given rational equation and uses the same L-function as `HasseWeil.lean`. A local alternative would be to restrict comparison to primes where the equation is $p$-integral and has nonsingular reduction. To obtain the intrinsic coefficient at all primes, one needs a minimal local model, including at bad primes. See [Mathlib LFunction.lean at d13f23b](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean#L37-L81) and [Reduction.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean#L273-L331).

## Reproduction

The standalone attachment [fc_live_refutation_repro.lean](fc_live_refutation_repro.lean) imports `FormalConjectures.Wikipedia.ModularityConjecture` directly and proves

```lean
theorem refute_upstream (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ¬ ModularityConjecture.modularityConjecture E
```

It also contains the raw point-count example, the nonsingularity checks and the denominator-zero lemma. Place the attachment in a checkout of the pinned upstream commit, then run:

```sh
lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture
lake env lean fc_live_refutation_repro.lean
```

Verified against live main `e688457d92e4b8e29c5b1d9929df72c01d00191a` on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The baseline build and the reproducer both exited zero with zero warnings. Lean printed

```text
'refute_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'ap_of_smooth_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'smallPrimes' depends on axioms: [propext, Classical.choice, Quot.sound]
'goodExamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'ratRed_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The reproduced proposition imports the upstream declaration itself. The five results have no dependence on `sorryAx` or additional axioms.

</details>
