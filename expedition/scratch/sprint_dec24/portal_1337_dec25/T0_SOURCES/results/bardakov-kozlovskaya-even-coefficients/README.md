# Bardakov–Kozlovskaya’s even-order multivalued-group conjecture

[Catalogue](../../CONTENTS.md) · [Proof](PROOF.md) · [Regime 2 derivations](REGIME2_DERIVATIONS.md) · [Internal audit](AUDIT.md) · [LaTeX manuscript](paper/main.tex) · [Zenodo preprint (DOI 10.5281/zenodo.24601452)](https://doi.org/10.5281/zenodo.24601452) · [Issue #174](https://github.com/1337isnot1337/solved-conjectures/issues/174)

**Computer-assisted proof.** [Atharvsinh Jadav](https://doi.org/10.5281/zenodo.24601452) proposed a coefficient sign law for all even orders and strict separation of the interior roots from order 132. The first conclusion implies [Bardakov and Kozlovskaya’s Conjecture 3.3(2)](https://arxiv.org/abs/2305.07261v1). This version includes [corrections](REVIEW.md) to the analytic estimates and interval programs after [counterexamples in review](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039). Separate OpenAI Codex sessions reviewed the revised argument. There is no independent human referee report or complete Lean proof here.

Mikhail Kornev’s later preprint [*Dimers and n-Valued Groups*, Theorem 6.3.1](https://arxiv.org/html/2612.02364v1#S6.SS3.Thmtheorem1) cites Jadav and gives a separate proof of nonvanishing and the sign law for even $`n`$. Substituting $`j=b`$ and $`k=c`$ in its sign exponent $`jk+(n+1)j+k`$ gives $`b(c+1)+c`$ modulo two. [Corollary 6.5.1](https://arxiv.org/html/2612.02364v1#S6.SS5.Thmtheorem1) counts real roots with multiplicity. The assertion about simple roots separated by the specified sample points below is stronger. The empirical pattern appears in [Issue #174](https://github.com/1337isnot1337/solved-conjectures/issues/174).

**Contributor:** **Atharvsinh Jadav** ([@Atharvsinh-codez](https://github.com/Atharvsinh-codez) · [ORCID `0009-0006-3671-6846`](https://orcid.org/0009-0006-3671-6846) · [athrix.me](https://athrix.me/) · [X `@athrix_codes`](https://x.com/athrix_codes)), prepared with a multi-agent research swarm powered by **Gemini 4 Neon Extra High**. Full standalone research and verification repository: [`Atharvsinh-codez/conjectures`](https://github.com/Atharvsinh-codez/conjectures).

The Codex review revisions include the regression tests, changes to the interval estimates and new derivations for [the Gaussian phase](G1-HARMONICS.md), [the continued fractions](G1-CONTINUED-FRACTIONS.md), [the finite phase comparison](G1-PHASE.md), [G2](G2-4-ROOT-BOUND.md), [G3 sectors](G3-SECTORS.md) and [poles in the strip](G3-NEAR-POLES.md). The [review record](REVIEW.md) distinguishes those revisions from the original submission.

**Lean status:** Not formalized in this repository (`⬜`). The programs use 50-digit interval arithmetic for the analytic estimates and exact integers for even degrees through 130. Their exit checks remain enabled under `python -O`.

Jadav’s [external Lean 4 Core package](https://github.com/Atharvsinh-codez/conjectures/tree/6c8354c70ee58c7902347b7f7a2d2b533f2328ae/lean) covers elementary identities, the case partition and small degrees through 12. The [scope note](https://github.com/Atharvsinh-codez/conjectures/blob/6c8354c70ee58c7902347b7f7a2d2b533f2328ae/lean/README.md) separates those statements from the estimates for arbitrary degrees. The package is outside this repository’s verification.

## Proposed result

For each positive integer $`n`$, let $`\zeta = e^{2\pi i/n}`$, $`\alpha^n = x`$, $`\beta^n = y`$, and let

```math
p_n(x, y, z) := \prod_{k=0}^{n-1}\left(z - (-1)^n(\alpha + \zeta^k \beta)^n\right) = \sum_{\substack{a,b,c \ge 0 \\ a + 2b + 3c = n}} c_{a,b,c}^{(n)}\, e_1^a e_2^b e_3^c
```

be the defining homogeneous degree-$`n`$ symmetric integer polynomial of the $`n`$-valued Buchstaber–Novikov group $`\mathbb{G}_n`$ on $`\mathbb{C}`$, written in the elementary symmetric basis $`e_1 = x+y+z`$, $`e_2 = xy+yz+zx`$, $`e_3 = xyz`$. For each $`0 \le c \le \lfloor 2m/3 \rfloor`$, set $`D_c := \lfloor (2m - 3c)/2 \rfloor`$ and define the univariate $`c`$-slice polynomial

```math
Q_c^{(2m)}(1, u) := \sum_{b=0}^{D_c} c_{2m-3c-2b,\, b,\, c}^{(2m)}\, u^b.
```

**Theorem 1.1 (Universal Sign Law and Slice Real-Rootedness).** For every even integer $`n = 2m \ge 2`$:

1. **Exact universal sign law:** Every admissible coefficient $`c_{a,b,c}^{(2m)}`$ ($`a + 2b + 3c = 2m`$) is nonzero and satisfies

```math
\mathop{\mathrm{sgn}}\!\bigl(c_{a,b,c}^{(2m)}\bigr) = (-1)^{b(c+1)+c} = (-1)^{b(a+1)+c} = (-1)^{k_1 k_2 + k_1 k_3 + k_2 k_3} = \begin{cases} (-1)^b & \text{if } c \text{ is even,} \\ -1 & \text{if } c \text{ is odd.} \end{cases}
```

2. **Slice real-rootedness:**
   - *Interior slices ($`n \ge 132`$, $`2 \le c \le \lfloor (2m-3)/3 \rfloor`$):* $`Q_c^{(2m)}(1, u)`$ has $`D_c`$ simple real roots — all strictly positive (with at least $`D_c - 1`$ in $`(0, 1/4)`$) when $`c`$ is even, and all strictly negative when $`c`$ is odd — strictly separated by the universal trigonometric sample points $`u_j = t_j/(1+t_j)^2`$, $`t_j = (-1)^c (\sin(j\pi/n)/\sin((j+c)\pi/n))^n`$.
   - *All four boundary families (all even $`n = 2m \ge 2`$):* $`Q_0^{(2m)}(1, u) = (1 - 4u)^m`$; the $`a = 0`$ and $`b = 0`$ slices are simple positive real-rooted in $`e_3^2/e_2^3`$ and $`e_3/e_1^3`$ via the Half-Size Lucas–Chebyshev resultant; and along $`c = 1`$, $`c_{2m-3-2b, b, 1}^{(2m)} = 2m\bigl((-4)^{b+1}\binom{m-1}{b+1} - \gamma_{b+1}\bigr) < 0`$ via Rolle real-rootedness of the palindromic polynomial $`A_{2m-1}^{(2m)}(u)`$ and Maclaurin's inequality.

**Corollary 1.2 (Bardakov–Kozlovskaya Conjecture 3.3(2)).** The sign law gives $`c_{a,b,c}^{(2m)}\ne 0`$ for every admissible triple at every even order $`n=2m\ge2`$. The separate prime-power divisibility statement in Part (1) follows by reducing the Wendt determinant in the [manuscript](paper/main.tex) modulo the prime.

## Proof outline and numerical targets

| Component | Exact Parameter Domain | Method / Arithmetic | Worst Certified Margin | Master Script |
| :--- | :--- | :--- | :--- | :--- |
| 1. Finite Base | Even $`n = 2, 4, \dots, 130`$ (33,417 coeffs) | Exact integer Newton + Kronecker | 0 zeros, 0 violations | [`verify/engine.py`](verify/engine.py), [`verify/stress_to_84.py`](verify/stress_to_84.py), [`verify/fast_certify_140.py`](verify/fast_certify_140.py) |
| 2. Resultants and 4 Boundaries | All even $`n \ge 2`$; $`c=0, a=0, b=0, c=1`$ | Depressed-Cubic & Lucas–Chebyshev resultants, Rolle, Maclaurin | Exact closed form | [`PROOF.md`](PROOF.md), [`algebra/probe_depressed_cubic.py`](algebra/probe_depressed_cubic.py), [`algebra/verify_c1_and_probe_c2.py`](algebra/verify_c1_and_probe_c2.py) |
| 3. Regime 1 | $`n \ge 84`$, interior, $`\kappa \ge 2.5`$ | 50-dps `mpmath.iv` closed-form 6-subcase bounds (0 search) | `+0.4699` ($`\kappa \ge 3`$) / `+0.07479` ($`\kappa \ge 2.5`$) | [`algebra/verify_regime1_complete.py`](algebra/verify_regime1_complete.py), [`algebra/verify_exact_identities_mp.py`](algebra/verify_exact_identities_mp.py) |
| 4–6. Zero-Crevice Partition, R2.1, 2A | Regime 2 ($`\kappa < 2.5, n \ge 132`$), $`c\kappa^2 \ge 42`$ | Mirror-root pairing, 50-dps `mpmath.iv` | `>= +0.220613`, 0 crevices | [`REGIME2_DERIVATIONS.md`](REGIME2_DERIVATIONS.md), [`analyst/certify_R2_1_and_2A_iv.py`](analyst/certify_R2_1_and_2A_iv.py) |
| 7. Sub-regime 2C-Upgrade | Regime 2, $`c q \kappa \le 0.90`$ | Pólya–Szegő + KL harmonics, 50-dps `mpmath.iv` | `+0.4414` ($`q=1`$) / `+0.2663` ($`q\ge 2`$) | [`analyst/certify_R2_3_iv.py`](analyst/certify_R2_3_iv.py) |
| 8. Piece G2 ($`D=0`$ Major) | $`c\kappa^2 < 42, cq\kappa \ge 0.85, d \ge 2`$ | Two-sided Fourier estimate, Euler–Maclaurin and annulus perturbation (`iv`) | `+0.26264` ($`q=1`$) / `+0.22820` ($`q\ge 2`$) | [`algebra/certify_G2_D0.py`](algebra/certify_G2_D0.py) |
| 9. Piece G1 (Minor Arcs) | $`c\kappa^2 < 42, q \ge 2`$, outside G2/G3 | HS duality + CF Fibonacci ladder + $`D_r^2`$-cancellation (`iv`) | `>= +0.03784` ($`\max\lvert\Phi^{\mathrm{ex}}\rvert \le 1.53215`$) | [`algebra/certify_G1_minor.py`](algebra/certify_G1_minor.py) |
| 10. Piece G3 ($`D\ne 0`$ Major) | Box G3, cases A1/A2/B/C/D (37 slices) | $`(1-w)`$-free IBP + finite sector identity and residues (`iv`) | `> 0.05` in each case | [`analyst/certify_G3_ABC_full_iv.py`](analyst/certify_G3_ABC_full_iv.py), [`analyst/certify_G3_D_full_iv.py`](analyst/certify_G3_D_full_iv.py) |

## Scope Notes

- The argument claims real-rootedness for all interior slices $`2 \le c \le \lfloor (2m-3)/3 \rfloor`$ at all even $`n \ge 132`$ and for the $`c = 0`$, $`a = 0`$, and $`b = 0`$ slices at all even $`n \ge 2`$. Along $`c = 1`$, strict negativity $`c_{a,b,1}^{(2m)} < 0`$ is proved for all even $`n \ge 4`$ directly via Maclaurin's inequality without claiming real-rootedness of $`Q_1^{(2m)}(1, u)`$ itself.
- The [internal audit](AUDIT.md) describes the submitted version. Its checksums and timings identify the original files. The [review record](REVIEW.md) explains the changes, the test cases and the separate question of analytical validity.

## Primary Sources

- V. G. Bardakov and T. A. Kozlovskaya, *Multivalued groups and Newton polyhedron*, *Sib. Elektron. Mat. Izv.* **20**:2 (2023), 1590–1596, [arXiv:2305.07261](https://arxiv.org/abs/2305.07261), DOI [10.33048/semi.2023.20.097](https://doi.org/10.33048/semi.2023.20.097), Conjecture 3.3(2).
- V. M. Buchstaber and M. Kornev, *n-Valued Groups, Kronecker Sums, and Wendt's Matrices*, [arXiv:2505.04296](https://arxiv.org/abs/2505.04296) (2025); journal version *Algebraic $`n`$-valued groups, cubics and Wendt matrices*, *Sb. Math.* **217**:8 (2026) (Wendt determinant formula and $`n^4`$-divisibility for primes $`n \ge 5`$, yielding Part (1) as a short corollary).
- I. Gaiur, V. Rubtsov, and D. van Straten, *Product formulas for the Higher Bessel functions*, [arXiv:2405.03015](https://arxiv.org/abs/2405.03015) (2024).

## Verification

Requires Python 3.10+ with `mpmath`, `sympy`, `numpy`, and `scipy` (`pip install mpmath sympy numpy scipy`). All scripts use explicit nonzero-exit validation (active under `python3 -O`). From the repository root:

```sh
# Boundary cases, identity checks and interval calculations
python3 -O results/bardakov-kozlovskaya-even-coefficients/verify/engine.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/verify/check_coverage.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/algebra/probe_depressed_cubic.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/algebra/verify_c1_and_probe_c2.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/algebra/verify_exact_identities_mp.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/algebra/verify_regime1_complete.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/analyst/certify_R2_1_and_2A_iv.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/analyst/certify_R2_3_iv.py

# Complete the integer checks through degree 130, then check the remaining interval estimates.
python3 -O results/bardakov-kozlovskaya-even-coefficients/verify/stress_to_84.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/verify/fast_certify_140.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/algebra/certify_G2_D0.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/algebra/certify_G1_minor.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/analyst/check_G3_return.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/analyst/certify_G3_ABC_full_iv.py
python3 -O results/bardakov-kozlovskaya-even-coefficients/analyst/certify_G3_D_full_iv.py --part all --workers 3

# Optional non-load-bearing empirical diagnostic (32 extreme finite-n Piece G3 corners)
python3 -O results/bardakov-kozlovskaya-even-coefficients/analyst/verify_G3_empirical_corners.py
```
