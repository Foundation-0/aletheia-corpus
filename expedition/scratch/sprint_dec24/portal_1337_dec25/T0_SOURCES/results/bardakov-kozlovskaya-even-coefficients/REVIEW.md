# Review of the even-order coefficient argument

**Status.** This version revises Atharvsinh Jadav’s [submitted version](https://github.com/1337isnot1337/solved-conjectures/tree/664d7465c39ef87e9e99af11f03b601a2442d9a1/results/bardakov-kozlovskaya-even-coefficients). OpenAI Codex prepared the revisions below in response to the [requested changes](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039). The source credits in the [overview](README.md) apply to the original work. Its [audit log](AUDIT.md), hashes and execution times predate the changes.

## Scope of the claim

For even $`n`$, Mikhail Kornev’s [Theorem 6.3.1](https://arxiv.org/html/2612.02364v1#S6.SS3.Thmtheorem1) gives nonvanishing and the sign. Substituting $`(j,k)=(b,c)`$ reduces $`jk+(n+1)j+k`$ to $`b(c+1)+c`$ modulo two. The preprint cites Jadav. [Corollary 6.5.1](https://arxiv.org/html/2612.02364v1#S6.SS5.Thmtheorem1) counts roots with multiplicity. That count alone leaves the claim of simple roots in the specified intervals for interior slices at $`n\ge 132`$ open to review. See [issue #174](https://github.com/1337isnot1337/solved-conjectures/issues/174).

## Sources and dates

[Bardakov and Kozlovskaya](https://arxiv.org/html/2305.07261v1) ask in Conjecture 3.3(2) for nonzero coefficients at even orders. The question about divisibility at prime powers is separate. See [Buchstaber and Kornev](https://arxiv.org/abs/2505.04296) for the determinant formula relevant to that question.

The [first version of Jadav’s preprint](https://doi.org/10.5281/zenodo.24601452) records the sign law and the separation claim. DataCite dates that version to 27 November 2026. [PR 1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105) opened on 28 November. [Kornev’s paper](https://arxiv.org/abs/2612.02364v1) was submitted on 1 December and cites Jadav. [Jadav’s second version](https://doi.org/10.5281/zenodo.24750591) followed on 2 December. These dates concern the statements and their publication. The review corrections are later.

A search on 23 December 2026 compared the source identifier, the authors’ names, multivalued group polynomials and root simplicity against the two repository branches, GitHub issues and proofs, DataCite, OpenAlex, Hexagon and Palomar. The [Omega registration](https://github.com/the-omega-institute/trureturing/issues/23420) concerns part (1). A [counterexample for general symmetric polynomials](https://doi.org/10.5281/zenodo.24766562) uses a different polynomial. The [work on toric dimers](https://arxiv.org/abs/2612.21013) concerns coefficient positivity along lattice lines. None of those comparisons gave an earlier proof of the sample-point separation claimed here. The [Conjectures.io catalogue](https://conjectures.io/results) timed out and Semantic Scholar rate-limited the citation query. The search is bounded and does not establish priority.

## Corrections to the submitted proof

1. **Theorem 3.1.** When $`m=3K`$, start with $`\eta^m=e_3`$ and take representatives $`\eta,\zeta\eta,\zeta^2\eta`$ with $`\zeta`$ primitive of order $`m`$. The three $`K`$th powers are the roots of $`z^3-e_3`$. The [symbolic test](algebra/probe_depressed_cubic.py) uses the resulting polynomial in $`z`$. It checks through $`m=9`$, including $`6`$ and $`9`$.
2. **Regime 1.** At $`(n,c,j)=(84,21,22)`$ the power in 1B-IIa is about $`0.04846462`$, larger than the original $`0.04579`$. The [interval program](algebra/verify_regime1_complete.py) now checks the enclosing $`0.04850`$ and other printed bounds against the expressions before decimal rounding.
3. **G2.4.** Reflection across the imaginary axis preserves the upper half-plane. The [new estimate](G2-4-ROOT-BOUND.md) treats positive and negative frequencies on separate lines, bounds numerator roots in both half-planes by local inversion, keeps the lower denominator pole outside the rectangle, and charges both sides and the endpoint correction. It also changes the far-arc comparison.
4. **G3.3.** With $`(n,c,j,r_0,p_0)=(1300,10,11,1,1)`$ the old center gave a zero boundary factor at the peak. The [integer regression](analyst/verify_G3_empirical_corners.py) checks the corrected center and peak windings independently of the floating-point quadrature. The [finite identity](G3-SECTORS.md) fixes the center and retains the positive small-root product and the winding phase. It uses residues inside and outside the unit circle. The [near-pole estimate](G3-NEAR-POLES.md) gives the bounds used by [the shared code](analyst/g3_poles.py).
5. **G3-A.** For $`(4796,51,53,1,1)`$ the old interpretation of $`s`$ gave a cap below $`r_0c\kappa^2`$. With $`u_0=0.485`$ the second jump also had the wrong sign. The [new projection calculation](G3_A.md) uses $`s=\tau u_0/(\pi|D|)`$ at each endpoint and keeps real and imaginary parts separately through the second and third jump terms.
6. **G3-D.** For $`(32000,30,31,1,1)`$ and $`u_0=0.42`$, the imaginary error at $`0.419`$ alone exceeds the former bound on the entire complex error. The [absolute phase estimate](REGIME2_DERIVATIONS.md#54-absolute-phase-in-the-g3-d-comparison) uses zeros at $`0`$ and $`1/2`$. The [regression](analyst/certify_G3_D_full_iv.py) covers both sides of $`u_0`$, the point itself and a point beyond $`1/2`$.
7. **Returning poles.** The [interval regression](analyst/check_G3_return.py) takes $`(n,c,j,r_0,p_0)=(121800,113,198,4,7)`$, $`u_0=0.501`$ and $`\theta=\pi-0.001`$. The second inward target occurs after the level curve turns. Its exponent is between $`27.94`$ and $`27.95`$, smaller than the former lower bound of $`30.65`$. The [strip argument](G3-NEAR-POLES.md) counts this branch separately.
8. **Valley bounds.** For G3-C and the harmonic tails of G3-D the [radius floor](REGIME2_DERIVATIONS.md#55-valley-estimates-for-g3-c-and-the-harmonic-tails-of-g3-d) gives the smaller of two exponents. The [axial calculation](G3-VALLEY.md) distinguishes a fixed radius from an exact saddle. It gives a Fourier-series estimate for trials without a sign guarantee on the first derivative.
9. **Rounding and scope.** G3-B starts its subdivision at the lower endpoint for $`19.2/\pi`$. A round trip through a machine float had omitted a short interval. The supplementary G3-A projection tests now also use even degrees. The G2 integral estimates use the [pure absolute integral](G2-7-ANNULUS.md) as denominator. The bounds in the text are rounded outward.
10. **Regime 2.** The [derivations](REGIME2_DERIVATIONS.md) now give the pointwise radii and oscillation bounds, the mirror estimates and the interpolation between phase samples. The interval programs use the revised bounds for 2A, 2C and the perturbation in G1.
11. **G1.** The [lattice expansion](G1-HARMONICS.md) uses $`|rj-kc|`$ in the integral. The [continued-fraction estimate](G1-CONTINUED-FRACTIONS.md) bounds the two terms in a pair together. The [finite phase comparison](G1-PHASE.md) includes the lattice density and the variation when the step height increases.
12. **Midpoint in Lemma 4.1.** At $`(n,c,j)=(84,21,22)`$ and $`(84,20,21)`$ the original upper bound on the midpoint for $`c,a_1`$ fails. To bound $`R_z`$, first shorten the interval to length two or three according to the parity of $`c`$. The new midpoint satisfies the bound.
13. **G3 contour.** The [common annulus calculation](G3-ANNULUS.md) compares the angular means without assuming a lower radius of $`0.05`$. The [shared interval helper](analyst/g3_annulus.py) bounds the loss by $`3\cdot10^{-16}`$ relative to the pure absolute mean.
14. **Integration by parts.** The manuscript now uses $`(1-w)A'=-Bw-Aw'`$ and $`W_{k+1}=(W_k/\zeta')'`$ as in the [derivations](REGIME2_DERIVATIONS.md).
15. **Regime 2A.** The near terms at $`\pm(\theta_c-2m\pi/n)`$ pair with $`\mp(\theta_c+2m\pi/n)`$ for $`m\le0.26c`$. Pairing on the same side would leave a linear phase. The [derivation](REGIME2_DERIVATIONS.md#13-mirror-roots-in-2a) treats the remaining terms individually.
16. **Regime 2C.** Use the unrounded lower bound for the degree in the cubic correction. Replacing $`525.477752\ldots`$ by $`525`$ would exceed the quoted upper bound.
17. **G2 saddle.** The [partition checker](verify/check_coverage.py) includes $`(n,c,j)=(500,2,4)`$. Here $`q=1`$ and the saddle lies inside the smallest root modulus. At $`\lambda=1/|b(0)|`$ the logarithmic loss at $`x`$ is at most $`2\pi^2 s x^2/(n(1-s)^2)\lt.245x^2`$ for nonzero $`x`$. The central term and the three pairs at distances one to three already give $`M_1^+\gt2=d`$. The increasing saddle equation places its solution below that radius. The proof uses neither ordering.
18. **G1 frequencies.** For $`c=4,j=6,r=3,k=4`$, the absolute frequency is $`|rj-kc|=2`$, divisible by $`q=2`$. The shifts are both $`1/2`$. The divisibility test uses the frequency divided by $`d=2`$. For the large-$`T`$ grid, the program now multiplies the variation once after summing upward jumps of the same heights used for the integral.
19. **G3 integral.** The [estimates for G3-B and C](G3-BC.md) include the normalization of the third-kernel remainder in G3-B. With $`s=\tau u/\pi`$ the substitution $`\tau=\pi s/u`$ contributes $`\pi^2`$ to the near terms that was absent in the submitted calculation. The [small-radius D estimates](G3-D-CURVATURE.md) keep the endpoint projections separate as well. The [integral comparison](REGIME2_DERIVATIONS.md#56-integral-comparison-in-cases-g3-a-b-and-c) explains the passage from curvature bounds to the normalized sector integrals.
20. **G1 backward errors.** At $`(n,c,j)=(1024,8,11)`$ the earlier error is $`3`$, below the old lower bound $`5`$. The [continued-fraction calculation](G1-CONTINUED-FRACTIONS.md#which-boxes-cover-a-point) starts with the current digit $`a_{k+1}`$ when stepping backwards. The [program](algebra/certify_G1_minor.py) checks all three indexing examples and uses a lower bound on that digit in both B2 branches. Where that estimate is too coarse the [residue calculation](G1-CONTINUED-FRACTIONS.md#direct-residue-calculation-for-short-b2-blocks) bounds the two signs together.

## Mathematical review on 22 and 23 December 2026

Separate OpenAI Codex reviewers examined the written arguments and interval programs. Review covered the resultant and boundary identities, the signs at the sample points, the root count in both parities, Regime 1 and the partition. The Regime 2 reviews covered the small and large root estimates in 2A, the rational sectors and error terms in 2C, the continued fractions and lattice estimates in G1, both Fourier signs and the annulus in G2, and the sectors, poles, signed projections, valley bounds and integral comparisons in G3. The revisions incorporate the corrections above. A further reviewer traced the argument from the boundary cases and sample signs through the regime split, the estimates on finite and unbounded ranges and the two root counts. Two reviewers also checked the direct residue calculation for B2. These were AI reviews. They rely on the interval implementation and do not independently verify the arithmetic library. No independent human referee report or Lean proof of the separation theorem is claimed.

## Scope of the numerical checks

The [reproduction commands](README.md#verification) check the integer arithmetic, boundary identities and the bounds supplied to the interval programs. The finite partition check through 300 exercises 2A, G1 and G2. It contains no point of 2C or G3. The old midpoint bounds fail for both stated examples at degree 84. The shorter intervals pass.

The 27 floating-point examples in the G1 program consist of 26 G1 points and a G3 point. At $`(n,c,j)=(3398,20,21)`$, the pair $`(r_0,p_0)=(1,1)`$ satisfies the four inner G3 conditions. The 28 G2 examples sample sector zero at the numerical saddle. When $`q>1`$ the sampled sector covers only part of the circle. The separate G3 diagnostic samples 32 examples. These examples test calculations at specific inputs. They cannot establish uniform bounds.

For the [external Lean files](https://github.com/Atharvsinh-codez/conjectures/tree/6c8354c70ee58c7902347b7f7a2d2b533f2328ae/lean), [`sample_point_count_exact`](https://github.com/Atharvsinh-codez/conjectures/blob/6c8354c70ee58c7902347b7f7a2d2b533f2328ae/lean/ConjecturesCore/BoundaryAndSample.lean#L116) counts indices, and the [cancellation identity](https://github.com/Atharvsinh-codez/conjectures/blob/6c8354c70ee58c7902347b7f7a2d2b533f2328ae/lean/ConjecturesCore/BoundaryAndSample.lean#L164) clears denominators in an algebraic equality. Neither supplies the analytic signs at the sample points. This review compared their statements only.

## Replay on 22 and 23 December 2026

The local checks used Python 3.12, `mpmath` 1.3.0, SymPy 1.14.0, NumPy 1.26.4 and SciPy 1.11.4. The programs ran with `python3 -O`. The integer checks found no missing coefficients, zeros or sign failures among 33,417 admissible indices for even orders through 130. The boundary checks, the circle identity examples and the 13,006 Regime 1 comparisons passed. The margin at the lower Regime 1 cutoff exceeded $`0.07479`$.

| Interval calculation | Lower bounds checked |
|---|---|
| 2A | $`0.220613`$ |
| 2C | $`0.4414`$ for $`q=1`$ and $`0.2663`$ for $`q\ge2`$ |
| G1 | $`0.03784`$ |
| G2 | $`0.26264`$ for $`q=1`$ and $`0.22820`$ for $`q\ge2`$ |
| G3-A1, A2, B and C | Each above $`0.05`$ |
| G3-D | Each of 37 intervals above $`0.05`$ |

The first correction to the G1 indices gave a phase upper bound of about $`1.66376`$, above $`\pi/2`$. That run failed. With the direct residue estimate, B2a was below $`1.20670`$ and B2b below $`1.20410`$. Both are smaller than the conservative caps in the proof and program. The worst branch is B1. After the finite phase correction the lower margin exceeded $`0.0378646`$.

The six runs of the [D checker](analyst/certify_G3_D_full_iv.py) used `--part D1`, `D2`, `D3a1`, `D3a2`, `D3b1` and `D3b2`, with two workers each. Their 3, 7, 7, 7, 7 and 6 intervals cover $`[1.05,40]`$ without gaps. The smallest reported margin was about $`0.055008`$ in D2.

The four main programs and two shared G3 modules used in this replay have the following SHA-256 digests. These refer to the revised files. The [original audit](AUDIT.md) identifies the earlier ones.

- [certify_G1_minor.py](algebra/certify_G1_minor.py)
  `3d5055da6b514b3fd95ba93ca8c0c80f0bc625e3ec288a5a64da2556f21e59ea`
- [certify_G2_D0.py](algebra/certify_G2_D0.py)
  `7b23411a7e0bb6d6059490fcf2ea8321dff18444fad6519d8f763d35511702c3`
- [certify_G3_ABC_full_iv.py](analyst/certify_G3_ABC_full_iv.py)
  `841376058d5b8757166cc5b7c8d54e2d70056b6163407a478a2cd5f3909da354`
- [certify_G3_D_full_iv.py](analyst/certify_G3_D_full_iv.py)
  `9fd17ed28010460f15f2f74bbb74410341a496e1476eb7beb8348ab459610fbe`
- [g3_poles.py](analyst/g3_poles.py)
  `2ae02f94a4f2ba98d09e1139cef5d1262b2f557e6e7730c89741c48987ed4725`
- [g3_annulus.py](analyst/g3_annulus.py)
  `3a31c83fd3dd218c91694e9ef80b8c98cd06bc9d15a99e7b59ea180cf6caacc2`
