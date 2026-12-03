# `EXP-P388-JACOBI-DFT-LEAN` Verification Report: Clean-Room Pure-`Init` Lean 4.36.0 Formalization of `0M+8S` Jacobi Quartic Doubling, Weber-8 Congruences, & Exact Vieta / Dirichlet $L(3, \chi_{-p})$ Sums

- **Study Directory:** `studies/p388_jacobi_dft_lean/`
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, pure Python stdlib, `0` GPU launches, `0` third-party ML/numeric packages)
- **License Quarantine & Provenance:** Strictly **clean-room** from standard public mathematics (Billet–Joye 2003, Bernstein–Lange 2007 EFD, Hisil–Wong–Carter–Dawson 2009 extended Jacobi quartics, classical Weber-8 CM quadratic forms, Cauchy/Euler cotangent polynomials, Newton–Vieta identities, and generalized Bernoulli $B_{3,\chi}$ Dirichlet $L$-function identities). **Zero** code, snippets, or text reused from `license:null` Portal 388 (`CassOnMars/rhoboat`).
- **Novelty Verdict (`Law 4`):** `N0` (clean-room formalization & exact-$\mathbb{Q}$/finite-field/40-digit certification of classical algebraic & number-theoretic operators).
- **Canonical Results SHA-256 (`results.json`):** `e2317860fb2e00b687853fe52e14bab7456f99ec8e8c040969276f9c00fd30ca`

---

## 1. Pure-`Init` Lean 4.36.0 Formalization Summary (`JacobiDoubling.lean`)

- **Toolchain & Dependencies:** `leanprover/lean4:v4.36.0`, `lake-manifest.json` has `packages: []` (`0` Mathlib, `0` Batteries, `0` external dependencies).
- **Build & Independent Kernel Verification:**
  - `lake build` (`JacobiDoubling` + `VerifyAxioms`): **PASS (`7` jobs, `0` errors, `0` warnings)**.
  - `leanchecker --fresh JacobiDoubling`: **`RC=0`**; `leanchecker --fresh VerifyAxioms`: **`RC=0`**.
- **Complete Axiom Footprint (`VerifyAxioms.lean`, `90 / 90` public theorems):**
  - `6` theorems: `[]` (zero axioms — pure kernel reduction / reflexivity)
  - `27` theorems: `[propext]`
  - `57` theorems: `[propext, Quot.sound]`
  - Forbidden axioms (`Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **`0`**

### 1.1 Algebraic `0M+8S` Extended Jacobi Quartic Doubling (`Section 2`)

On the classical Jacobi quartic $E_a : Y^2 = X^4 + 2a X^2 Z^2 + Z^4$ in extended weighted projective coordinates $(X : Y : Z : XX : ZZ)$ of weights $(1, 2, 1, 2, 2)$ with invariants $XX = X^2$ and $ZZ = Z^2$, precomputing only the curve constant $c_a = 8(1 - a^2)$, the `0M+8S` doubling formula `dbl0M8S` computes:

| Step | Formula | Op Class | Algebraic Value on $E_a$ |
|---|---|---|---|
| `S1` | `U = sq XX` | `S` (1) | $X^4$ |
| `S2` | `V = sq ZZ` | `S` (2) | $Z^4$ |
| `S3` | `B = sq (X + Z)`, `E = B - XX - ZZ` | `S` (3) | $2 X Z$ |
| `S4` | `E2 = sq E`, `W2 = 2*(U + V) + a*E2` | `S` (4), `D` (1) | $4 X^2 Z^2$, $2 Y^2$ |
| `S5` | `F = sq (E + Y)`, `X3 = 2*F - 2*E2 - W2`, `Z3 = 4*(V - U)` | `S` (5) | $8 X Y Z = 4 X_{\mathrm{canon}}$, $4(Z^4 - X^4) = 4 Z_{\mathrm{canon}}$ |
| `S6` | `XX3 = sq X3` | `S` (6) | $16 X_{\mathrm{canon}}^2$ |
| `S7` | `ZZ3 = sq Z3` | `S` (7) | $16 Z_{\mathrm{canon}}^2$ |
| `S8` | `E4 = sq E2`, `Y3 = ZZ3 + a*XX3 + c_a*E4` | `S` (8), `D` (2–3) | $16 Y_{\mathrm{canon}}$ |

Key cleared-denominator universal `Int` theorems proved unconditionally for **all** `a, X, Y, Z, XX, ZZ : Int` (including `a = 0`, zero division operators or degenerate `Z`-denominators, and zero finite-field sampling):
- `dblCanon_onCurve`, `dblCanon_Y_alt`, `dblCanon_Y_sq_decomp` ($Y' = Z'^2 + a X'^2 + 8(1 - a^2) X^4 Z^4$)
- `dbl0M8S_eq_scale4_dblCanon`: `(dbl0M8S a P).toJPoint = scaleJ 4 (dblCanon P.toJPoint)`
- `dbl0M8S_extValid`: exact curve closure AND `XX3 = X3^2`, `ZZ3 = Z3^2` invariant preservation
- `dbl0M8S_projEq_dblCanon`, `dbl0M8S_affine_equiv` (cleared-denominator affine equivalence at $Z=1$)
- `dbl0M8S_idExt` & `dbl0M8S_idExt_projEq` (`(0, 1, 1) -> (0, 16, 4) ~ (0, 1, 1)`)
- `dbl0M8S_ord2Ext` & `dbl0M8S_ord2Ext_projEq` (`(0, -1, 1) -> (0, 16, 4) ~ (0, 1, 1)`)
- `dbl0M8S_negExt`, `dbl0M8S_scaleExt`, `dbl0M8S_sign_mutation_fails` (Lean R5 negative control)
- `addCanon_comm`, `addCanon_self_eq_dblCanon`, `addCanon_id_right`, `addCanon_id_left`, `addCanon_neg_cancel`
- `jacobi_to_weierstrass_cubic` & `weierstrass_cubic_to_jacobi` (cleared-denominator forward and inverse maps with Weierstrass cubic $W^2 = 2(S + a)(S^2 - 1)$; full $\mathbb{F}_p$ round-trip verified in Python §2.2)

### 1.2 Weber-8 CM Quadratic Form Congruences & Multi-Base Hazard Bounds (`Section 3`)

Proved universally for **all** `n, t, D, v : Int`:
- `cm_norm_twist_product` & `cm_norm_twist_product_Dv2`: $(n + 1 - t)(n + 1 + t) = (n - 1)^2 + D v^2$
- `weber8_parity` ($2 \mid t \land 2 \mid v$), `weber8_div8_v_and_t_mod4` ($8 \mid v \land t \equiv 2 \pmod 4$)
- `weber8_mod16_divisibility` ($n \equiv 1 \pmod{16}, D \equiv 7 \pmod 8 \implies 16 \mid M_- \lor 16 \mid M_+$)
- `weber8_twist_other_mod16` (one twist is $0 \pmod{16}$, the other is $4 \pmod{16}$) & `weber8_product_div64` ($64 \mid M_- M_+$)
- `weber8_mod64_v_div16` ($16 \mid v \implies 64 \mid M_\pm$) & `weber8_mod64_v_mod16_eq8_exact_v2` ($v \equiv 8 \pmod{16} \implies v_2(M_\pm) = 4$)
- `weber8_sharpness_D_mod8_eq3` (R5 sharpness witness: `n=1, t=1, D=3, v=1` breaks `16 | M_±`)
- `multiBase_hazard_monotone`, `multiBase_hazard_lt_half`, `multiBase_speedup_strict` (cleared-denominator integer inequalities encoding monotonicity, `< 1/2` ceiling, and $K \ge 3$ speedup threshold for $(K - 1) / (2K)$)

### 1.3 Universal Vieta Factorization, Newton Power Sums, Cleared Binomial Identities, & Odd Dirichlet $B_{3,\chi}$ (`Sections 4–6`)

- `polyFromRoots_vieta_full`: universal Vieta's theorem for arbitrary `roots : List Int` and all `j ≤ roots.length`
- `newton_p1`, `newton_p2`, `newton_p3`, `shifted_sum_p1`, `shifted_sum_p2` (algebraic power-sum and `r + 1` shifted-root identities on `List Int`)
- `choose_1`..`choose_5`, `cot_vieta_e1_exact`, `cot_sq_full_sum_identity` (direct algebraic rewrite of `cot_vieta_e1_exact`), `csc_sq_vieta_exact`, `cot_vieta_e2_exact`, `cot_pow4_newton_exact`, `csc_pow4_newton_exact`: universal **cleared-denominator combinatorial binomial Vieta/Newton identities** for all odd $n = 2m + 1$ encoding the closed forms $(n-1)(n-2)/3$, $(n^2 - 1)/3$, and $(n^2 - 1)(n^2 + 11)/45$. *Scope boundary:* Pure-`Init` Lean contains no real/complex analysis or `cot`/`csc`; the analytic root-placement bridge identifying $\{\cot^2(\pi k/n)\}$ as roots of the cotangent polynomial and the trigonometric sums $\sum_{k=1}^{n-1} \cot^2(\pi k/n)$, $\sum_{k=1}^{n-1} \csc^2(\pi k/n)$, $\sum_{k=1}^{n-1} \csc^4(\pi k/n)$ themselves are verified numerically in `verify_jacobi_dft.py` (§2.4, polynomial residual $< 10^{-42}$, sum error $< 10^{-50}$).
- `oddChar_S0_eq_zero`, `oddChar_S2_eq_p_S1` ($S_2 = p S_1$), `oddChar_B3_identity` ($\sum \chi(a)(2a^3 - 3pa^2 + p^2 a) = 2(S_3 - p^2 S_1)$), `oddChar_B3_div6` ($6 \mid (S_3 - p^2 S_1)$ for arbitrary $\chi$ and all $p$ coprime to $6$), and kernel-reduced Legendre witnesses `dirichlet_B3_witness_p3/7/11/19/23`.

---

## 2. Independent Pure-Python Oracle Verification (`verify_jacobi_dft.py`)

### 2.1 Dual Operation-Count Audit (`0M+8S`)

| Audit Channel | Variable-Variable `M` | Squarings `S` | Curve-Const `D` | Small Shifts (`2,4,8`) | Add/Sub | Forbidden Ops | R5 `1M+7S` Control |
|---|---:|---:|---:|---:|---:|---:|---|
| Static Python `ast` Walk (`dbl_0m8s_kernel`) | `0` | `8` | `3` | `4` | `11` | `0` | Caught `M=1` (`E * Y`), `S=7` |
| Dynamic `_TrackedVal` Tape (`F_101`, `a=2`, `(1, 39)`) | `0` | `8` | `3` | `4` | `11` | `0` | Caught `M=1`, `S=7` |

Squaring targets verified in AST order: `XX`, `ZZ`, `X + Z`, `E`, `E + Y`, `X3`, `Z3`, `E2` (exact `0M+8S`).

### 2.2 Exhaustive Finite-Field $\mathbb{F}_p$ & Exact-$\mathbb{Q}$ Jacobi Quartic Verification

Across `40` nonsingular curves over `8` balanced prime fields (`4` primes $p \equiv 1 \pmod 4$, `4` primes $p \equiv 3 \pmod 4$), `2392` affine points (100% exhaustive, including `112` 4-torsion / $Z'=0$ edge cases, identity `(0, 1)`, and 2-torsion `(0, -1)`), `9568` projective rescalings, `2312` Weierstrass cubic forward/inverse round-trip checks, and `5072` iterated 8-step extended doublings matched with **`0` mismatches**:

| Prime `p` | `p mod 4` | Curves Tested (`a`) | Affine Points Verified | 4-Torsion Edge Cases (`Z'=0`) | Projective Checks | Mismatches |
|---:|---:|---:|---:|---:|---:|---:|
| `17` | `1` | `5` | `86` | `28` | `344` | `0` |
| `23` | `3` | `5` | `118` | `20` | `472` | `0` |
| `29` | `1` | `5` | `134` | `12` | `536` | `0` |
| `43` | `3` | `5` | `198` | `8` | `792` | `0` |
| `61` | `1` | `5` | `302` | `16` | `1208` | `0` |
| `83` | `3` | `5` | `390` | `8` | `1560` | `0` |
| `101` | `1` | `5` | `518` | `12` | `2072` | `0` |
| `131` | `3` | `5` | `646` | `8` | `2584` | `0` |

Exact-$\mathbb{Q}$ (`fractions.Fraction`, characteristic 0) verified all 7 rational points (including `(a=8, x=1/2, y=9/4) -> (12/5, 281/25)`, `(a=7, x=1, y=4) -> Z3=0`, `(0, 0, 1) -> (0, 1)`, `(0, 0, -1) -> (0, 1)`, `(a=4, x=2, y=7) -> (-28/15, 1441/225)`, `(a=13, x=2, y=11) -> (-44/15, 3889/225)`, and `(a=13/6, x=4/3, y=31/9) -> (-744/175, 617089/30625)`).

#### R5 Single-Fault Negative Controls on $\mathbb{F}_{61}$ (`a = 2`, `66` points)

| Mutant ID | Fault Injected | Curve-Closure Failures | Affine Mismatch Failures | Detected |
|---|---|---:|---:|---|
| `R5_SIGN_FLIP_Y3` | `+ c_a * E4 -> - c_a * E4` | `64` | `64` | `True` |
| `R5_COEFF_Y3_7` | `8*(1-a^2) -> 7*(1-a^2)` | `64` | `64` | `True` |
| `R5_SIGN_FLIP_Z3` | `4*(V - U) -> 4*(U - V)` | `0` | `64` | `True` |
| `R5_COEFF_X3_DROP_W2` | `2*F - 2*E2 - W2 -> 2*F - E2 - W2` | `64` | `64` | `True` |
| `R5_BROKEN_INVARIANT_XX` | Corrupt input `XX -> XX + 1` | `64` | `66` | `True` |

### 2.3 Weber-8 CM Quadratic Form & Multi-Base Hazard Verification

- Exhaustive search over $n \le 16385$ ($n \equiv 1 \pmod{16}$) and $D \le 127$ ($D \equiv 7 \pmod 8$) verified **`1676`** integer solutions of $4n - t^2 = D v^2$: 100% satisfy $8 \mid v$, $t \equiv 2 \pmod 4$, $(16 \mid M_- \land M_+ \equiv 4 \pmod{16}) \lor (16 \mid M_+ \land M_- \equiv 4 \pmod{16})$, and $64 \mid M_- M_+$.
- Mod-64 refinement (`n ≡ 1 mod 64`): **`176`** solutions with $16 \mid v$ all satisfy $64 \mid M_\pm$; **`242`** solutions with $v \equiv 8 \pmod{16}$ all satisfy exact $v_2(M_\pm) = 4$.
- Public SEC 2 `secp256k1` group order satisfies $n \equiv 1 \pmod{64}$.
- **R5 sharpness negative control (`D ≡ 3 mod 8`):** **`61`** counterexamples found where neither $M_-$ nor $M_+$ is divisible by `16`.

### 2.4 Exact Rational Vieta Trigonometric Sums & 40-Digit Three-Way Dirichlet $L(3, \chi_{-p})$ Certification

All exact rational Vieta sums matched 80-digit `decimal.Decimal` trigonometric evaluations to $< 10^{-50}$ (and cotangent polynomial root residuals $P_m(\cot^2(\pi k / p)) < 10^{-42}$, numerically certifying the analytic trigonometric root-placement bridge absent from Pure-`Init` Lean):

| Odd Prime `p` | $\sum_{k=1}^{p-1} \cot^2(\pi k / p)$ | $\sum_{k=1}^{p-1} \csc^2(\pi k / p)$ | $\sum_{k=1}^{p-1} \csc^4(\pi k / p)$ |
|---:|---:|---:|---:|
| `3` | `2/3` | `8/3` | `32/9` |
| `5` | `4` | `8` | `96/5` |
| `7` | `10` | `16` | `64` |
| `11` | `30` | `40` | `352` |
| `13` | `44` | `56` | `672` |
| `17` | `80` | `96` | `1920` |
| `19` | `102` | `120` | `2976` |
| `23` | `154` | `176` | `6336` |

Three completely independent oracles for $L(3, \chi_{-p}) = R_3(p) \frac{\pi^3}{\sqrt{p}}$ — (1) exact generalized Bernoulli closed form $R_3(p) = \frac{2(S_3(p) - p^2 S_1(p))}{3 p^3}$, (2) 80-digit Euler–Maclaurin direct Hurwitz-zeta series ($M=120$, $K=26$ exact Bernoulli numbers with programmatic $k=27$ first-omitted-term remainder check $< 10^{-60}$ inside `dec_hurwitz_zeta3`, actual worst $< 2 \times 10^{-88}$), and (3) exact finite trigonometric sum $\frac{\pi^3}{2 p^3} \sum_{a=1}^{p-1} \chi_{-p}(a) \cot(\pi a / p) \csc^2(\pi a / p)$ — empirically certified via 3-way agreement to **$< 10^{-45}$** (identical across all 40 decimal digits) for all 5 target primes:

| Prime `p` | `S1(p)` | `S3(p) - p^2 S1(p)` | Exact Rational `R_3(p)` | 40-Digit $L(3, \chi_{-p})$ (3-Way Agreed) |
|---:|---:|---:|---:|---|
| `3` | `-1` | `2` | `4/81` | `0.8840238117500798567430579168710118077479` |
| `7` | `-7` | `48` | `32/343` | `1.0933430694295335719765798150077002347802` |
| `11` | `-11` | `198` | `12/121` | `0.9271481823696551249916271393598117731323` |
| `19` | `-19` | `1254` | `44/361` | `0.8669983923684360969493489078245374854773` |
| `23` | `-69` | `3312` | `96/529` | `1.1732789016107538567118591344833475065741` |

- **R5 Dirichlet Negative Control (`p = 7`):** flipping $\chi_{-7}(1) \to -\chi_{-7}(1)$ produces $|\Delta L| > 0.1$ (detected immediately).
- **Short-Weierstrass Vieta Collinearity:** verified **`403`** distinct-`x` point additions on $y^2 \equiv x^3 + b \pmod p$ for $p \in \{7, 11, 19, 23\}$ satisfy $x_1 + x_2 + x_3 \equiv m^2 \pmod p$ with `0` exceptions.

---

## 3. Reproducibility & Hygiene Gates

- **Canonical SHA-256:** `e2317860fb2e00b687853fe52e14bab7456f99ec8e8c040969276f9c00fd30ca`
- **3x `-I` Determinism (`env -u`):** `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` emit strictly bit-identical `stdout` (zero timing/RSS on `stdout`; telemetry restricted to `--show-telemetry` on `stderr`, host-dependent peak RSS `~21.7–24.4 MiB <= 100.0 MiB`, wall time `~0.12 s`).
- **Programmatic Report Parity:** `python3 -I -B verify_jacobi_dft.py --check-report REPORT.md` validates Markdown tables row-by-row and cell-by-cell (op-count, prime-field, R5 mutant, Vieta, and Dirichlet tables), summary scalars, exact-$\mathbb{Q}$ cases, and full non-telemetry sibling `results.json` parity.
- **Audit Gate:** `audit-check --scripts --lean-audit --allow-project-import JacobiDoubling --safety-scan --include-host-hygiene --strict-ancestors` (`0` findings, `r4=1/1`, `.lake` cleaned after `leanchecker --fresh` certification).
