# Markov MVT balls, sharp second derivatives, and Lehmann-Temple

Exact-rational transfer of two verified-compute operators into polynomial enclosures and symmetric pencil bounds. Riemann-hypothesis framing, the numerical wall constant, and the infinite-dimensional gap claim are not used.

Oracle: `markov_legendre_ns/markov_legendre_ball.py`
Script SHA256: `09244a30673eedf185ff484d800b446b61cd59174cce5a361742312b47c97d55`
Stdout SHA256 (all three modes): `b30d4690731e95bf3dc30c3fb81ada5f596eae7c96d5ee4fb9f8d6a95249ceea`

## Operators kept

Markov mean-value ball. On an interval with midpoint `m` and radius `r`, if `|f'| <= M` then `f` lies in the ball `(f(m), M*r)`. The Legendre form used by the midpoint evaluator is `|P_k'(x)| <= k(k+1)/2` for `x` in `[-1, 1]`. The same pattern applies to Chebyshev: `|T_k'(x)| <= k^2` and `|U_k'(x)| <= k(k+1)(k+2)/3`.

Rump positive-definiteness and the Lehmann-Temple pencil bound. For a symmetric pencil `(A, B)` with `B` positive definite, a Rayleigh quotient `rho`, a separator `tau > rho`, and a residual solved in the `B` inner product give the lower bound `rho - sigma^2 / ((tau - rho) v^T B v)`. The algebraic form `tau - gamma` matches this value exactly on the test pencils (difference 0).

## Constants proved in the oracle

For every degree `n <= 100`, in exact `Fraction` arithmetic:

- `P_n(1) = 1`, `P_n'(1) = n(n+1)/2`, and `P_n'` equals the positive Legendre sum.
- `T_n'(1) = n^2`, `T_n' = n U_{n-1}`, and `T_n^2 + (1-x^2) U_{n-1}^2 = 1`. The last identity is what gives `|T_n| <= 1` on `[-1, 1]`.
- `U_n(1) = n+1` and `U_n'(1) = n(n+1)(n+2)/3`.
- Second derivatives at the endpoint, which are the maxima on `[-1, 1]`:
  - `P_n''(1) = (n-1)n(n+1)(n+2)/8`
  - `T_n''(1) = n^2(n^2-1)/3`
  - `U_n''(1) = (n-1)n(n+1)(n+2)(n+3)/15`

The maxima are certified by converting each polynomial into the Chebyshev basis and checking that every coefficient is nonnegative and sums to the endpoint value. With `|T_k| <= 1`, the uniform norm equals the endpoint value. These second-derivative constants sit under the brothers bound `n^2(n^2-1)/3 * ||p||_inf`. At `n = 100` the brothers constant is `2.6143790e+0` times the Legendre value and `4.8067770e+0` times the Chebyshev-U value. The large-`n` Legendre factor is `8/3`. The `n = 100` factor is the exact rational `8*100/(3*102)`.

The `[-1, 1]` caps are false at `x = 101/100`. For `P_40` the slope over the cap is `1.6486927e+1`. A ball that uses the Legendre cap on `[1, 1.02]` misses `P_20(1.02)` by `5.6302819e+0`.

## Three enclosures

Every width below is a radius, half the interval width. The grid is families `P`, `T`, `U`, degrees `10, 20, 40, 60, 80, 100`, radii `1e-12, 1e-9, 1e-6`, center `1/2`.

- Naive 3-term interval recurrence: Bonnet for `P`, the Chebyshev recurrence for `T` and `U`, plus a Chebyshev-basis interval Clenshaw.
- Exact midpoint plus the first-derivative Markov ball.
- Taylor ball: `|p'(m)|*r + (M2/2)*r^2` with the sharp `M2` above.

Centered Clenshaw at a rational midpoint equals Horner (width 0). That check is required on every row. Sample points of each enclosure are required to lie inside the naive interval, the Clenshaw interval, the Markov ball, the Taylor ball, and the Bernstein coefficient hull.

Markov contains the Bernstein hull on 54/54 rows. Taylor contains the Bernstein hull on 54/54 rows. Bernstein is the honest local falsifier: at `x = 1/2` it is hundreds of times tighter than the global Markov cap once `n` is large.

Reproduction at `x = 1/2`, `r = 1e-15`, Legendre, naive radius over Markov radius:

| n | naive/Markov | Markov radius | rel digits of Markov |
| --- | --- | --- | --- |
| 10 | `8.7371110e-1` | `5.5000000e-14` | `+12.53` |
| 25 | `1.2974572e+2` | `3.2500000e-13` | `+11.57` |
| 50 | `3.9385598e+6` | `1.2750000e-12` | `+10.39` |
| 80 | `2.2829986e+12` | `3.2400000e-12` | `+9.88` |
| 100 | `1.9827510e+16` | `5.0500000e-12` | `+10.08` |

At `n = 80` the exact 8-digit mantissa is `2.2829986e+12`, which is the published float `2.26e12`. At `n = 10` the naive ball is tighter. The Markov cap is the global worst-case slope. It prevents the exponential wrapping that shows up by `n = 80` (`P_80`, `r = 1e-6`, naive/Markov `2.2831029e+12`; `T_100` at the same radius is `1.0368996e+17`). It is not a local improvement at low degree.

Endpoint cell, center `1-r`, interval `[1-2r, 1]`, `r = 1e-6`. Markov over the sampled half-width is `1.0001045e+0` for `P_20` and `1.0016209e+0` for `P_80`. The first-order ball is nearly sharp there. With the sharp `M2`, Taylor/Markov is slightly below 1 (`P_80`: `9.9919112e-1`, `T_80`: `9.9893486e-1`, `U_80`: `9.9934491e-1`).

`U_20(1/2) = U_80(1/2) = 0`. Relative digits are undefined (`value0`). The absolute enclosure still holds.

Near a root, `r = 1e-6`, with `|p(m)|` under the Markov radius and still larger than a few local Lipschitz steps:

| family | n | center | rel Markov | rel Taylor | rel Bernstein |
| --- | --- | --- | --- | --- | --- |
| P | 40 | `-3.8768417e-2` | `-1.61` | `+0.59` | `+0.60` |
| T | 40 | `-3.9255815e-2` | `-1.00` | `+0.60` | `+0.60` |
| U | 20 | `-7.4726093e-2` | `-1.56` | `+0.60` | `+0.60` |

Global Markov relative digits go negative while the Bernstein hull stays near `+0.60`. This is the exact-fraction guard behind the receipt value `-0.98`. The receipt itself is a minimum over 5005 balls (`strict_rel` false, analytical sections not proved). It is not a line printed by one Legendre evaluator, and it is not a positive-precision certificate.

## Buckmaster sources

Text scan of `certificate/nsorbit` (sources only, nothing imported):

- Exact rational Bonnet in `holds/splines.py`, and `fmpq_poly` Legendre in `plane/check_dual.py` plus several `count/` and `holds/` modules.
- Naive float or torch 3-term recurrence in `models/cell_models.py`, `bounds/second_model_suprema.py`, and `defect/projected.py`.
- Arb pointwise 3-term recurrence in `cells/suprema.py`.
- `orbit/tables.py` `chebyshev_majorant` is a Bernstein-ellipse truncation.
- `plane/check_dual.py` `positive_definite` is a midpoint Cholesky factor plus an infinity-norm row-sum residual below 1. Same family as the Rump residual test, with the infinity norm in place of Frobenius.
- `bounds/bernstein.py` builds `SplineCells.Q` as the sqrt image of an enclosure of `1-x^2`. `weights/tail.py` requires every knot `x < 1` to satisfy `1-x >= 1e-4`.

Hits for `Markov` or `k*(k+1)/2`: 0. On an exact rational node the `fmpq` path already has width 0, so a derivative ball does not improve it. The derivative ball is the right replacement only where a float or Arb recurrence is already carrying a positive radius.

## Polar cell `x = 1 - u^2`

Algebraic identity, exact: `1 - (1-u^2)^2 = u^2 (2-u^2)`. So `sqrt(1-x^2) = |u| sqrt(2-u^2)` wherever both sides are defined.

On every left neighborhood of `x = 1` the derivative of `sqrt(1-x^2)` is unbounded. For every positive rational `M = a/b`, the secant of the function on `[1-h, 1]` with `h = b^2/(a^2+b^2)` has square `(2a^2+b^2)/b^2 > M^2`. No finite Markov constant exists on a cell that contains the branch point.

On the cutoff cell `[1-1e-4, 1]` the exact image of `sqrt(1-x^2)` is `[0, sqrt(2e-4 - 1e-8)]`. Its half-width displays as `7.0708910e-3` from both the lower and upper integer-square-root bounds at 8 digits. That half-width is optimal: the function attains both ends. The `SplineCells.Q` formula multiplies by `(1+1e-12)` and adds `1e-15`; the resulting upper bound still displays as `7.0708910e-3`. The float `7.071e-3` is `sqrt(2e-4)/2`, which drops the `-delta^2` term.

The pullback `u*sqrt(2-u^2)` on `u` in `[0, 1e-2]` has a Taylor remainder at most `4.4197488e-12` at degree 3 and at most `3.4532741e-21` at degree 7 (Lagrange form, rational upper bound). Certified ratios of image half-width over those remainders are at least `1.5998400e+9` and `2.0475904e+18`. The floats `4.420e-12`, `3.453e-21`, `1.600e9`, and `2.048e18` match these bounds to about three figures.

The ratio compares an approximation remainder with a range half-width. The range of `Q` on that cell remains `7.0708910e-3`. The Buckmaster sources were not edited. No CFL number was measured. The Takebe integral figures `1.90e-4` and `5.38e-13` were not re-run in this oracle.

## Pencil tests

Dirichlet Laplacian, `n = 6`. LDL reconstruction matches. The explicit inverse matches. Gershgorin only gives `lambda >= 0`. The infinity-norm coercivity constant from the inverse row sums is `1.6666666e-1`. An LDL bisection finds a positive shift `1.9806226e-1`. A Frobenius perturbation of size `c/2` on the corner stays positive definite, and the Cauchy step `|x^T E x|^2 <= ||E||_F^2 ||x||^4` holds. A corner shift `-(c+2)` is refused, and `[[1, 3], [3, 1]]` is refused. The discrete biharmonic `L^2` is positive definite; its Gershgorin lower bound is `-4.0000000e+0`, and the LDL search gives `3.9228659e-2`.

Sturm counts on the 2 by 2 Laplacian isolate eigenvalues 1 and 3, including the case where the eigenvalue sits on the left endpoint of the isolating interval. On `n = 6`, Temple with `v_i = i(n+1-i)` produces `rho = 2.0000000e-1`, `lower = 1.9483356e-1`, proved `<= lambda_1`. Two instances of the Lehmann inner-product identity have error 0. The finite-element mass pencil (diagonal `2/3`, off-diagonal `1/6`) gives `rho = 2.0689655e-1` and Temple lower `1.9978707e-1`, proved `<= lambda_1`.

## Charts M and MT

`D(v) = (1-v^2)^2 + v^4` and `2(v^2-1/2)^2 + 1/2` have the same coefficients, so `D(v) >= 1/2` for every rational `v`, with equality at `v^2 = 1/2`. The Schwarzian of `r |-> r/(r+L)` has cleared numerator `-2 L s^3 + 2 L s^3`, so it is 0.

On chart M, `t = r/(r+1)`, the integer profile `(1-t)/D(t)^(1/2)` satisfies `|g'| <= 9/2` on `[0, 1]`, using `D >= 1/2`, `|D'| <= 2`, and `sqrt(2) < 3/2`. The fractional profile `(1-t)^(1/2)/D(t)^(1/4)` has no finite Markov constant: for every positive rational `M`, the secant on `[1-h, 1]` with `h = b^2/(a^2+b^2)` has square at least `M^2 + 1`.

On chart MT, `1-t = v^2`, the fractional profile `v/D(v)^(1/4)` satisfies `|f'| <= 18/5` on `[0, 1]`. The bound is `3 * 2^(1/4)` and `(6/5)^4 = 1296/625 > 2`. The float truncation table (`1.97e-7`, `2.78e-15`, `4.552e-15`, `3.12e11`) is not adopted. `chart_float_truncation = N0`.

## Tags

The five labels that were written `N1` on the first pass are `N0`. Each finite check still passes. The tag is the scope, not the arithmetic.

- `absolute_wrapping = N0`. The 54-row grid passes. That is not a theorem for every degree and every radius.
- `relative_digits_global_markov = N0`. Near a root the same ball has negative relative digits.
- `off_interval_constant = N0`. The `[-1, 1]` caps fail at `101/100`.
- `sharp_legendre_second_derivative = N0`. The Chebyshev certificate runs through degree 100. It is not a theorem for every `n`.
- `buckmaster_exact_path_needs_markov = N0`. Exact `fmpq` width is already 0. Zero Markov hits in the tree.
- `buckmaster_naive_float_path = N0`. The float and torch recurrences are present. Presence is not a verified replacement.
- `rump_lehmann_algebra = N0` outside the tested `n = 6` pencils. `ns_infinite_dim_gap = N0`.
- `arip_receipt_rel_digits = N0`.
- `pole_pullback_remainder = N0` as a range reduction. The Lagrange upper bounds remain valid. `pole_image_radius_reduced = N0`.
- `chart_M_fractional_no_finite_markov = N1`. The secant square beats every positive rational constant.
- `chart_MT_lipschitz_18_over_5 = N1`. `|f'| <= 18/5` on `[0, 1]`.
- `chart_M_integer_lipschitz_9_over_2 = N1`. `|g'| <= 9/2` on `[0, 1]`.
- `chart_float_truncation = N0`.

The Buckmaster scan root is the sibling tree `buckmaster_upstream_stage/navier-stokes/certificate/nsorbit`, resolved from the script file. The source no longer contains an absolute home path.

## R4

`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all exit 0 with one stdout hash, `4a259906917b0580f43ad4f57be460b812110643b33fdd7eaecec16992fa08f6`. Wall times on this run: 3.444s, 3.547s, 3.504s. Script SHA256: `40b13906426e5a2e4d5a103bb31213ad3e3b4543d9940f2131b433893f7d5fec`. No bare `assert`. `math.log10` is used only to format an integer mantissa. Comparisons, radii, square-root bounds, and the chart Lipschitz constants are `int` and `Fraction`.

## For the Lean and audit passes

The integer inequalities to formalize next to the existing ball and pencil algebra are `k(k+1)/2`, `k^2`, `k(k+1)(k+2)/3`, and `(k-1)*k*(k+1)*(k+2)/8 <= k^2*(k^2-1)/3`. The pole result that is ready to audit is the remainder-versus-image pair above, with the range left at `7.0708910e-3`.
