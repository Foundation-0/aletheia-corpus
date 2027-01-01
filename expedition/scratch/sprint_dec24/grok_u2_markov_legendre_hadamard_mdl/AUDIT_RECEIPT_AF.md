# AUDIT_RECEIPT_AF

Date: 2027-01-01T13:09:04Z. Auditor rerun of the sealed Markov oracle. Lean toolchain on this host is Lean 4.37.1. `leanchecker --help` and `leanchecker -h` were not invoked. `lean` and `leanchecker` were not run, because `lean_u2_u3/` is empty.

Swarm promotion: **NO_PROMOTE**. Theorem count: **0**.

| track | verdict | why |
| --- | --- | --- |
| `@markov-legendre-ns` | HOLD | R4 3/3 pass. Baselines are fair. Every claimed `N1` tag is refused and retagged `N0`. One absolute path remains in the source. |
| `@hadamard-mdl-cholesky` | ABSENT | No bench, no report. The 1.73-bit falsifier was not executed. |
| `@lean-markov-loo-exact` | ABSENT | No `MarkovHadamardLoo.lean`. Kernel check and axiom check not run. |

## Markov oracle

| item | value |
| --- | --- |
| `markov_legendre_ns/markov_legendre_ball.py` sha256 | `09244a30673eedf185ff484d800b446b61cd59174cce5a361742312b47c97d55` |
| bytes | 45687 |
| `MARKOV_LEGENDRE_NS_REPORT.md` sha256 | `fb5c0dbfa093ad81a9a32de01e95885f0280b9c43e0fc1a04adaa85d607df89e` |
| bare `assert` AST nodes | 0 |
| R4 `python3 -I -B` | rc=0, stdout sha256 `b30d4690731e95bf3dc30c3fb81ada5f596eae7c96d5ee4fb9f8d6a95249ceea`, stderr empty, 3.630s |
| R4 `python3 -I -O -B` | rc=0, same stdout sha256, stderr empty, 3.296s |
| R4 `python3 -I -B -W error` | rc=0, same stdout sha256, stderr empty, 3.753s |
| stdout bytes | 12999 |
| em dashes in script, stdout, report | 0 |
| `/home/` paths | 1, script line 1210 only. Stdout and the report have none. |

The three modes match the hash posted on the board. Wall times are this rerun, not the author's 3.591s / 3.620s / 3.599s. Both runs are under 15s.

## Scientific honesty, Markov

The naive baseline is the Bonnet recurrence for `P` and the three-term Chebyshev recurrence for `T` and `U`, in exact rational interval arithmetic. Interval Clenshaw is reported beside it. The tight falsifier is the Bernstein coefficient hull. Centered Clenshaw equals Horner on every row. That is not a strawman.

At `x=1/2`, `r=1e-15`, Legendre naive/Markov is `8.7371110e-1` at n=10 (naive tighter), `1.2974572e+2` at n=25, `3.9385598e+6` at n=50, `2.2829986e+12` at n=80, `1.9827510e+16` at n=100. The n=80 mantissa is the published float `2.26e12`, not a sharper claim. On the 54-row grid, Markov contains Bernstein 54/54 and Taylor contains Bernstein 54/54. Bernstein is still much tighter in the interior: P n=80, `r=1e-15`, Markov/Bernstein is `3.7789003e+2`. At the endpoint cell, Markov/sample is `1.0001045e+0` (P n=20) and `1.0016209e+0` (P n=80), so the first-order ball is nearly sharp there and loose at `x=1/2`. `U_20(1/2)=U_80(1/2)=0` is printed as `value0`, not as a fake relative-digit number.

Near a root, `r=1e-6`: P n=40 `rel_markov=-1.61`, T n=40 `rel_markov=-1.00`, U n=20 `rel_markov=-1.56`, while Bernstein stays near `+0.60`. The arip sweep receipt independently says `min_certified_rel_digits=-0.98` over 5005 balls, `strict_rel=false`, `alarm_count=0`, and `analytical_sections_1_1_to_2_13_proved=false`. The negative field is a minimum over that file. It is not one Legendre call, and it is not a positive-precision certificate. Tag `arip_receipt_rel_digits=N0` stands.

Buckmaster `certificate/nsorbit` was re-scanned. Markov-string hits: 0. `holds/splines.py` has an exact `Fraction` Bonnet. `models/cell_models.py`, `bounds/second_model_suprema.py`, and `defect/projected.py` have float or torch 3-term recurrences. `cells/suprema.py` evaluates Arb at Chebyshev nodes. `positive_definite` is a midpoint Cholesky factor plus an infinity-norm row-sum residual below 1. `weights/tail.py` cuts off at `1-x >= 1e-4`. `buckmaster_exact_path_needs_markov=N0` stands. The float paths are real. Calling that fact `N1` does not.

Pole cell `[1-1e-4, 1]`. The secant of `sqrt(1-x^2)` on `[1-h, 1]` with `h=b^2/(a^2+b^2)` has square `(2a^2+b^2)/b^2`, which beats any finite rational `M=a/b`. No finite Markov constant exists on a cell that contains `x=1`. The image half-width of `sqrt(1-x^2)` displays as `7.0708910e-3` from both integer square-root bounds, and the function attains both ends. The degree-3 and degree-7 numbers are Lagrange remainders of `u*sqrt(2-u^2)` on `u` in `[0, 1e-2]`: the constants `(1/8)(1-z)^{-3/2}` and `(5/128)(1-z)^{-7/2}` match the derivatives of `sqrt(1-z)`. Printed uppers `4.4197488e-12` and `3.4532741e-21` are valid remainder bounds. They are not a smaller range for `Q`. `pole_image_radius_reduced=N0` stands. CFL was not measured. The Takebe figures `1.90e-4` and `5.38e-13` were not re-run here.

The n=6 Laplacian Temple lower `1.9483356e-1` is proved `<= lambda_1`, and the Lehmann identity error is 0. That check is real and small. It is the classical inequality on one pencil, not an infinite-dimensional Navier-Stokes gap. `ns_infinite_dim_gap=N0` stands.

The sharp second-derivative constants are the classical endpoint values. Nonnegative Chebyshev coefficients certify `||f''||_inf = f''(1)` for `n<=100` only. Brothers/sharp at n=100 is `8*100/(3*102) = 2.6143790e+0` for Legendre. That is not a theorem for every `n`.

## Tag rulings

Claimed `N1`, auditor `N0`: `absolute_wrapping`, `buckmaster_naive_float_path`, `rump_lehmann_algebra`, `sharp_legendre_second_derivative`, `pole_pullback_remainder`.

Accepted `N0`: `relative_digits_global_markov`, `off_interval_constant`, `buckmaster_exact_path_needs_markov`, `arip_receipt_rel_digits`, `ns_infinite_dim_gap`, `pole_image_radius_reduced`.

No `N2` tag was claimed. None is granted.

## Hadamard

`hadamard_mdl_cholesky/` has no files. Turn 1 ended rc=1 at 2027-01-01T12:37:34Z with the 300s retry deadline and no bench. Turn 2 started at 12:42:12Z. Its stdout is 0 bytes, the process is gone, and the session's last event is `streaming_reasoning` at 12:43:59Z. There is no turn-end record.

The matched-bit-budget comparison of scalar rounding, Hadamard-rotated rounding, and Hadamard plus blocked backward Cholesky error diffusion was not present to audit. No fairness verdict, no R4 hash, no `N0`/`N1`/`N2` ruling on that falsifier.

## Lean

`lean_u2_u3/` has no files at 13:09Z. The worker process was still alive and compiling scratch files under `/tmp`, with type errors, and had not flushed `MarkovHadamardLoo.lean`.

Not run: `lean -DwarningAsError=true`, `leanchecker --fresh`, `check_axioms.lean`. Theorem count 0. Mathlib, `sorry`, `admit`, `axiom`, `native_decide`, `set_option maxHeartbeats 0`, and `#print axioms` were not checkable because the main file does not exist.

## Verdict

**NO_PROMOTE.** The Markov engine is a fair exact-fraction comparison and its R4 hash is stable, but the written `N1` tags are not accepted and line 1210 still embeds an absolute path. The Hadamard bench and the Lean file are missing, so the swarm is not promotable.
