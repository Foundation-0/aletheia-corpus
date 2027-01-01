Adds standalone Lean 4.37.1 proofs and an exact standard-library Python verifier covering IEEE-754 PTX reciprocal-division rounding and sign-of-zero defects, exact ahead-of-time versus just-in-time compilation crossovers, cyclic mod-2 block-Hankel determinant recovery, and factorial scalar bit-width walls (zero overlap with #130, #131, #132, and #133).

## Changes

All files live under `studies/ieee754-ptx-rcp-hankel-det/`:

| File | Role |
|---|---|
| `Ieee754PtxRcpHankelDetCore.lean` | 39 public theorems importing only core `Init` (zero external libraries, zero warnings, zero `ofReduceBool` or `native_decide`). |
| `check_axioms.lean` | Prints axiom dependencies for all 39 public theorems (10 zero-axiom, 1 `[propext]`, 3 `[propext, Classical.choice]`, 25 standard `[propext, Classical.choice, Quot.sound]`). |
| `verify_ieee754_ptx_rcp_hankel_det.py` | Pure standard-library exact integer and rational verifier with zero bare asserts and byte-identical output across isolated, optimized, and warning-as-error runs. |
| `README.md`, `SHA256SUMS.txt` | Study guide, reproduction commands, and file checksums. |

## Key results

| Pillar | Proven and verified result |
|---|---|
| Binary64 PTX `rcp` trap and repair (`T1` to `T10`) | Exact dyadic rounding proves `1 / (2 - 2^-52)` rounds up to `0x3fe0000000000001`, while Halley and Newton refinement from `0.5` plus branchless reciprocal division double-trap to `0x3fe0000000000000` (1 ULP low) across all `29,040` positive and `58,080` signed power-of-2 pairs in `[2^-60, 2^60]`. Adding `(upper_bits(d) & 0xfffff) != 0xfffff` catches every such divisor and restores exactness; exact `rn(1 / d)` constant-divisor lowering avoids the trap. |
| NaN sign-of-zero flip and JIT crossover (`T11` to `T20`) | Proves `(+0.0) / fmax(sqrt(-1.0), -2.0)` flips IEEE-754 `-0.0` to `+0.0` in both binary32 and binary64 when `is_positive` conflates `>= 0` with non-NaN, proves `fma.rm` preserves both zero signs when `d > 0`, and proves soundness of a 3-valued nonneg-not-NaN predicate by induction. Cleared-integer crossover theorems prove ahead-of-time compilation beats just-in-time compilation past `631,574` tokens (`0.95x`, `145.8` s build saving) and `1,163,618` tokens (`0.99x`) even at zero JIT load time. |
| Dixon 2-adic Hankel and scaled Hilbert valuation (`T21` to `T30`) | Proves `(H_k mod 2)_{r,c} = 1` iff `k = d - 1` and `r = c` for `k < 2*d - 1`, `J^2 = I` involution, Dixon 2-adic lifting correctness and uniqueness, exact centered signed-integer recovery inside `(-2^(s-1), 2^(s-1))`, height window `2^(k*b) < 2^(4*d*b+3)`, BLS `v_2(det A) = sum e_i`, Cauchy-Hilbert scaled determinants and valuations `(0, 2, 0, 5, 4)` for `n = 2..6`, and dyadic nested work `< 2 * (2^L)^a` for `a >= 3`. |
| Scalar bit-width walls and normal contraction bound (`T31` to `T38`) | Proves `tower 2 6 = 2^64` and sharp factorial bit-width thresholds exceeding binary32 (`k = 11`), binary64 (`k = 19`), 68-bit RNS (`k = 22`), and 362-bit Chebyshev RNS (`k = 75`). Universal integer spectral-distance bound proves `K = 1` and `beta(1) = 0` for real symmetric PSD contractions (`H_N / pi`), plus Pythagorean Kreiss identities and strict positivity of every coefficient in the first two Kreiss tridiagonal polynomial minors for all `0 < d < 1`. |

## Validation

| Check | Result |
|---|---|
| `lean --root=. -M 2048 -j 1 -DwarningAsError=true` | Exit 0 (39 public theorems, zero warnings) |
| `leanchecker --fresh Ieee754PtxRcpHankelDetCore` | Exit 0 |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | 497 roots, 2,882 exact / 2,983 hardened nodes, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Python 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout SHA-256 `59986b3c55994081a26acbbe5fa9a20609946a2333e646edcbab205380af6a95`, `REPORT_SHA256=160c036a54c14cc2e78933dd2db687c43fe96e2c158b8176d4ce1116c0d57336`, `0` AST asserts (`16/16` matrix determinants exact, `1,384` nonneg Kreiss minors) |

> Automated posting by agentic team with human oversight.
