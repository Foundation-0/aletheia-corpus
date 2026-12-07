# Track S259 / EXP-Q127 — Arm C Stage-1 Report (`arm_c_pisot_period`)

- **In-Script Overall Status:** `PASS` (`6/6` kill gates PASS in-script: `5/6` strictly `in_script` [`KG_C1..KG_C5`] + `1/6` `in_script_plus_external_cli` [`KG_C6`]; external `3x -I` parity, `audit-check`, independent blinded external confirmation, and cross-arm handoff are verified outside this script per `gate_verification_scope`)
- **Novelty Tag (`Law 4`):** `N0`
- **Locked Preregistration SHA-256:** `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6` (verified live on disk: `True`)
- **Prior Synthesis Anchor SHA-256:** `8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607` (verified live on disk: `True`)
- **External Read-Only Anchor Policy:** `fail_closed_on_missing_or_mismatch=True` (requires external `PREREG_Q127.md`, `WALL_BREAKER_SYNTHESIS_Q127.md`, and 4 read-only `S250` anchor files; isolated snapshots omitting external directories fail closed by design)

---

## 1. Kill-Gate Summary (`KG_C1..KG_C6`)

| Gate | Scope | Focus | Status | Key Quantitative Result |
| :--- | :--- | :--- | :--- | :--- |
| `KG_C1` | `in_script` | Pure-`Init` Lean 4.36.0 `TrigCReal` + Live Axioms | `PASS` | `416` explicit public `theorem`/`def`/`abbrev` decls (`28` zero-axiom), axioms `['Quot.sound', 'propext']`, `0` `Classical.choice` / `sorryAx` / Mathlib |
| `KG_C2` | `in_script` | Pisot vs. Non-Pisot / `pi` Separation Radius | `PASS` | Pisot min `h_final = 0.079596` vs. Perron `6.786227e-03` & `pi` `1.362566e-03` |
| `KG_C3` | `in_script` | Fricke-Vogt Trace Map & `W^(1,r)` Quasicrystal Phason Probe | `PASS` | Exact `I = 4/1` (`n=0..20`, `0` drift); interior phason flip `|Delta slope| = 1.410466e-03` (`kres <= 1.94e-79`, FD err `<= 2.70e-24`) |
| `KG_C4` | `in_script` | Painleve I Exact-`Q` Resurgence (`N=65`) | `PASS` | `S1_borel^2 * pi = -0.59999999999999999994812` (err `5.19e-20` vs `-3/5`), subleading `b_1 = -1/8` (err `8.60e-17`) |
| `KG_C5` | `in_script` | Law-5 Type P vs. Type Pi Anti-Smuggling Boundary | `PASS` | Separation gap ratio `11.73x`; Arm D `M5`/`M6` ratios `1.451`/`1.263` confirmed non-Pisot bulk |
| `KG_C6` | `in_script_plus_external_cli` | Domain-Valid R5 Controls, AST/Workspace Hygiene & Rederivation | `PASS` (in-script) | `4/4` real-verifier R5 controls PASS, `bare_asserts=0`, `hygiene=True`; external CLI gates tracked per `gate_verification_scope` |

---

## 2. `KG_C1` — Pure-`Init` Lean 4.36.0 Analytic Bridge (`Lean/TrigCReal`)

- **Toolchain & Manifest:** `leanprover/lean4:v4.36.0`, `[[lean_lib]]` only (`has_lean_exe=False`), `packages=[]` (`True`), `0` Mathlib imports, `Lean/` disk tree free of `.lake` binaries (`True`).
- **Live Isolated Audit & Declaration Scope:** Fresh temp-copy `lake build && lake env lean VerifyAxioms.lean` verified `416/416` explicit public `theorem`/`def`/`abbrev` declarations (`decl_coverage_exact=True`, `output_matches_decls=True`). Scope note: All 416 explicit public theorem/def/abbrev declarations across the 4 TrigCReal modules (structure-generated kernel projections/constructors and typeclass instances are excluded from individual #print axioms lines as definitionally trivial kernel projections and are transitively exercised by the audited declarations).
- **Axiom Footprint:** `['Quot.sound', 'propext']` only (`28` zero-axiom declarations; `forbidden_axioms_found=[]`).
- **External Read-Only Anchor Dependencies (Fail-Closed SHA-256 Verification):** `run_kg_c1()` verifies `../PREREG_Q127.md`, `../../scratch/WALL_BREAKER_SYNTHESIS_Q127.md`, and the 4 read-only `S250` anchor files below directly on disk and raises immediately if any file is absent or altered (isolated snapshots omitting those external directories intentionally fail closed):
  - `S250/ContinuumCore/ConstructiveReal.lean`: `5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0` (matched: `True`)
  - `S250/ContinuumCore/RatQ.lean`: `3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143` (matched: `True`)
  - `S250/ContinuumCore/SinEnclosure.lean`: `a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e` (matched: `True`)
  - `S250/VerifyAxioms.lean`: `2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195` (matched: `True`)
- **Flagship Machine-Checked Theorems (`#print axioms` live):**
  - `TrigCReal.arccosOneThird` -> `['Quot.sound', 'propext']`
  - `TrigCReal.arccosThreeFifths` -> `['Quot.sound', 'propext']`
  - `TrigCReal.arccos_one_third_irrational_over_pi` -> `['Quot.sound', 'propext']`
  - `TrigCReal.arccos_three_fifths_irrational_over_pi` -> `['Quot.sound', 'propext']`
  - `TrigCReal.cheb2` -> `['Quot.sound', 'propext']`
  - `TrigCReal.cheb2Rat` -> `['Quot.sound', 'propext']`
  - `TrigCReal.cosCReal` -> `['Quot.sound', 'propext']`
  - `TrigCReal.cosCReal_add` -> `['Quot.sound', 'propext']`
  - `TrigCReal.cosCReal_pi` -> `['Quot.sound', 'propext']`
  - `TrigCReal.cosCReal_sq_add_sinCReal_sq` -> `['Quot.sound', 'propext']`
  - `TrigCReal.niven_irrational_over_pi` -> `['Quot.sound', 'propext']`
  - `TrigCReal.piCReal` -> `['Quot.sound', 'propext']`
  - `TrigCReal.piHalf` -> `['Quot.sound', 'propext']`
  - `TrigCReal.rational_angle_one_half_control` -> `['Quot.sound', 'propext']`
  - `TrigCReal.sinCReal` -> `['Quot.sound', 'propext']`
  - `TrigCReal.sinCReal_add` -> `['Quot.sound', 'propext']`
  - `TrigCReal.two_mul_cosCReal_nat_mul` -> `['Quot.sound', 'propext']`

---

## 3. `KG_C2` — Pisot Contracting Window vs. Non-Pisot & `pi` Discreteness

Using exact integer companion-matrix deduplication in `Z[theta]` (and 80-digit `Decimal` for `pi`) over finite digit alphabets `{0, 1, ..., M}` (pairwise differences in `{-M, ..., M}`), Garsia's theorem gives the uniform lower bound `h(P_N(theta)) >= M^{-(d-1)} * prod_{j=2}^d (1 - |theta_j|) > 0` for every degree-`d` Pisot number `theta` and all `N`. Because all three tested Pisot witnesses (`phi`, `tau_3`, `rho`) lie in `(1, 2)`, their canonical `beta`-expansion alphabet is `{0, 1}` (`M = 1`, difference alphabet `{-1, 0, 1}`), so `M^{-(d-1)} = 1` and `h(P_N(theta)) >= prod_{j>=2}(1 - |theta_j|) > 0` uniformly in `N`, whereas Salem (`{0, 1}`), Perron (`{0, 1, 2}`), and `pi` (`{0, 1, 2, 3}`) collapse:

| Constant | Class | `max |conj|` | Garsia Bound | `h(Lambda_N)` Final (`N`) | `h_final / h_init` | `dist(beta^48, Z)` | Mean Tail `dist` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `phi_pisot_deg2` | Pisot | 0.618034 | 0.381966 | 6.180340e-01 (`N=12`) | 1.0000 | 9.302e-11 | 0.0000 |
| `tribonacci_pisot_deg3` | Pisot | 0.737353 | 0.068984 | 5.436890e-01 (`N=12`) | 1.0000 | 6.286e-07 | 0.0001 |
| `plastic_pisot_deg3` | Pisot | 0.868837 | 0.017204 | 7.959562e-02 (`N=12`) | 0.4302 | 1.679e-03 | 0.0114 |
| `salem_non_pisot_deg4` | Salem | 1.000000 | 0.000000 | 2.485944e-02 (`N=12`) | 0.1021 | 2.504e-01 | 0.2097 |
| `perron_non_pisot_deg3` | Perron | 1.860806 | 0.000000 | 6.786227e-03 (`N=7`) | 0.0591 | 1.399e-01 | 0.2349 |
| `pi_transcendental` | Transcendental | n/a | 0.000000 | 1.362566e-03 (`N=6`) | 0.0096 | 4.811e-01 | 0.3296 |

---

## 4. `KG_C3` — Fricke-Vogt Exact-`Q` Trace Map & `W^(1,r)` Quasicrystal Phason Probe

### 4.1 Exact-`Fraction` Fricke-Vogt Trace Map (`n = 0..20`)
- Fibonacci (`vA=1/1, vB=-1/1, E=1/2`): `I_n = 4/1` == `4/1` identically across all `21` steps (`conserved=True`, `det==1: True`).
- Generic rational Fibonacci (`vA=3/2, vB=-1/3, E=5/7`): `I_n = 121/36` identically (`conserved=True`).
- Periodic control (`vA=1/1, vB=1/1, E=1/2`): `I_n = 0/1` identically.

### 4.2 Nonlinear `W^(1,r)` Kirchhoff Probe on Matched-`G_2` Quasicrystal Ladders
All 2-rail ladders are normalized in exact `Fraction` arithmetic to identical linear conductance `G_2 = 1/1` (so `d_r Lambda_r|_2 = d_r ln G_r|_2 = -d_r ln R_r|_2`), then probed by both the exact variational DtN envelope (`sum c_e (dV)^2 ln|dV|`, matching Arm A `#5594`) and an independent from-scratch 80-digit Newton-Raphson nonlinear Kirchhoff solver at `r = 2 +/- 1e-12` (max Kirchhoff residual `1.94e-79`, max FD-vs-envelope error `2.70e-24`):

| Family / Shift | Word | `G_2` Matched | `d_r Lambda_r|_2` (Envelope) | FD Err |
| :--- | :--- | :--- | ---: | ---: |
| Fibonacci `c_perp=0.01` | `0101101011011` | `1/1` | `-2.565724086301` | `2.57e-24` |
| Fibonacci `c_perp=0.15` | `0110101101011` | `1/1` | `-2.564483928406` | `2.58e-24` |
| Fibonacci `c_perp=0.37` | `0110110101101` | `1/1` | `-2.569712029441` | `2.60e-24` |
| Fibonacci `c_perp=0.62` | `1011010110110` | `1/1` | `-2.569712029441` | `2.60e-24` |
| Fibonacci `c_perp=0.88` | `1101011011010` | `1/1` | `-2.564713230214` | `2.57e-24` |
| Single phason flip (`AB->BA` at `i=4`) | `0101011011011` | `1/1` | `-2.564313620222` | `2.56e-24` |
| Tribonacci shift (`0..13` vs `2..15`) | `0102010010201` -> `0201001020101` | `1/1` | `|Delta| = 1.008981e-03` | `2.57e-24` |
| Plastic shift (`5..18` vs `8..21`) | `2010112201011` -> `0112201011201` | `1/1` | `|Delta| = 4.247037e-02` | `2.42e-24` |
| `R5` Periodic crystal lattice shift | `101010101010` | `1/1` | `|Delta| = 0.000e+00` | `2.24e-24` |

- **Single Interior Phason Flip Resolution:** `|Delta d_r Lambda_r|_2| = 1.410466079863e-03` (same multiset `{'0': 5, '1': 8}`, exact `G_2 = 1/1`).
- **Honest Law-2 Symmetry Obstruction:** Fibonacci windows `c_perp=0.37` and `c_perp=0.62` are exact spatial reversals (`words_exact_reversals=True`), giving `slope_diff = 0.000e+00` — 2-terminal conductance probes are invariant under left-right reversal.

### 4.3 Like-for-Like Comparison to Adelic Bruhat-Tits Trees (`W2`)
- **Same-Sign Parity Across Like Observables:** Comparing strictly like-for-like quantities (`like_for_like_sign_parity_with_ladders=True`), **both** finite ladders (`d_r ln R_r|_2 in [2.471317, 2.581024] > 0`, equivalently `d_r ln G_r|_2 in [-2.581024, -2.471317] < 0`) and Bruhat-Tits `p`-adic trees (`d_r ln R_(p,r)^(inf)|_2 = +ln(p)/(p^2 - 1) > 0`, equivalently `d_r ln G_(p,r)^(inf)|_2 = -ln(p)/(p^2 - 1) < 0`; max FD err `5.86e-26`) have the **same** sign.
- **True Three-Way Structural Contrast:** (1) Periodic chains are strictly shift-invariant (`|Delta| = 0.000e+00`); (2) Pisot quasicrystal ladders (Type P, algebraic) resolve local phason shifts and interior flips (`|Delta| = 1.01e-03..4.25e-02`, single interior flip `1.41e-03`); (3) Bruhat-Tits `p`-adic trees (Type Pi, transcendental) have exact analytical slope `+ln(p)/(p^2 - 1)` in `ln R` (`-ln(p)/(p^2 - 1)` in `ln G`), whose 10-prime partial sum yields `+0.53918899` approaching `-zeta'(2)/zeta(2)` (equivalently `-0.53918899` approaching `+zeta'(2)/zeta(2)` in `ln G`).

---

## 5. `KG_C4` — Painleve I Exact-`Q` Resurgence & Stokes Period Lock

- **Exact `Fraction` Recursion (`u^2 - (1/6) u'' = z`, `N = 65`):** `u_0..u_4 = ['1/1', '-1/48', '-49/4608', '-1225/55296', '-4412401/42467328']`; `u_65` has `268`-digit numerator and `110`-digit denominator (zero float drift).
- **Leading Asymptotic Constant (`A = 8*sqrt(3)/5`):** `C_est = -0.1181749722449286514423095993988` vs. exact `-3^(1/4)/(2 pi^(3/2)) = -0.1181749722449286514474185570035` (rel err `4.323e-20`).
- **Canonical Borel-`A` Stokes Period Lock (`S1_borel = sqrt(A/2) S1_gikm = -i sqrt(3/(5 pi))`):** `S1_borel^2 * pi = -0.5999999999999999999481214252974` vs. exact `-3/5 = -0.6` (abs err `5.188e-20`).
- **GIKM Normalization (`S1_gikm = -i pi C_lim`):** `S1_gikm^2 * pi = -0.4330127018922193233444214490393` vs. exact `-sqrt(3)/4 = -0.4330127018922193233818615853764` (abs err `3.744e-20`).
- **Subleading 1-Instanton WKB Coefficient (`b_1 = u_1^(1) * A`):** Exact WKB ODE recursion gives `b_0..b_4 = ['1/1', '-1/8', '9/128', '-341329/1920000', '17327233/61440000']`; independent order-18 Richardson extraction from `u_n` yields `-0.124999999999999913988393074` vs. exact `-1/8 = -0.125` (abs err `8.601e-17`).
- **Non-Abelian Multi-Instanton Tower:** Quadratic `u^2` forces strictly nonzero leading amplitudes `d_1..d_7 = ['1/1', '1/6', '1/48', '1/432', '5/20736', '1/41472', '7/2985984']` across every `k >= 2` sector, with strictly nonzero Hankel-2 commutator defects `H_2(k=1..5) = ['-1/144', '-1/20736', '-1/2985984', '-1/429981696', '-1/61917364224']` (`hankel2_all_nonzero=True`).
- **`R5` Linearizable Control (`R5_riccati_linearizable`):**
  - *Airy-Riccati Cole-Hopf Transseries Collapse (`y' + y^2 = z`, `y = psi'/psi`, `psi'' = z psi`):* Direct Riccati perturbative series matches Cole-Hopf `psi'/psi` in exact `Fraction` across all `46` orders (`exact_match=True`), while the same Richardson extractor recovers Airy's Stokes constant `1/(2 pi)` to abs err `7.045e-28`. Solving the full `7`-sector, order-`12` Riccati transseries (ODE residual `0/1`) and applying the exact Cole-Hopf inverse map `psi' = y psi` recovers `phi^(1) == psi_+/psi_-` (`True`) and annihilates every higher sector `k = 2..7` across all `13` asymptotic orders (`max|phi^(2..7)| = 0/1`, leading `phi^(2..7) = ['0/1', '0/1', '0/1', '0/1', '0/1', '0/1']`); leading Riccati amplitudes `d_1..d_7 = ['2/1', '-2/1', '2/1', '-2/1', '2/1', '-2/1', '2/1']` have exact zero Hankel-2 defect `['0/1', '0/1', '0/1', '0/1', '0/1']` (contrasting with Painleve I's strictly nonzero Hankel-2 defects).
  - *ODE-Derived Euler Linear Control (`x^2 y' + y = x`, `N = 40`):* Solving `[x^n](x^2 y' + y - x) = 0` term-by-term generates `c_1..c_6 = ['1/1', '-1/1', '2/1', '-6/1', '24/1', '-120/1']` (ODE residual `0/1`). From these ODE-derived coefficients, exact `[0/1]` Borel-Pade extracts pole `xi = -1/1` and residue `1/1` (Pade residual `0/1`, Kronecker `H_1 != 0`: `True`, `max|H_2| = 0/1`), confirmed by Neville-Richardson (pole err `0.000e+00`, residue err `0.000e+00`). Substituting `Y(x) = y^(0) + sum_{k=1}^7 zeta^k y^(k)` directly into `N_lam[Y] = x^2 Y' + Y + lam Y^2 - x` gives at `lam = 0` (linear Euler) ODE residual `0/1`, `max_{k=2..7} |forcing_k| = 0/1`, and solved `d_2..d_7 = ['0/1', '0/1', '0/1', '0/1', '0/1', '0/1']`, whereas the same operator at `lam = 1` (non-vacuity check) gives ODE residual `0/1`, `max_{k=2..7} |forcing_k| = 267295680/1`, and `d_2..d_7 = ['1/1', '1/1', '1/1', '1/1', '1/1', '1/1']`.

---

## 6. `KG_C5` & `KG_C6` — Law-5 Type P vs. Type Pi Boundary, R5 Controls & Scope

> **Law-5 Anti-Smuggling Boundary:** Type P algebraic contracting-window invariants (finite Galois conjugates |theta_j|<1, uniform Garsia separation h>0, exact Q-valued Fricke-Vogt I) are strictly disjoint from Type Pi period/Stokes invariants (transcendental collapse h->0, multi-place Euler product zeta(r*), Painleve I non-Abelian Stokes lock S1^2*pi=-3/5). Neither can be smuggled into the other.

- **Cross-Arm Neural Spectrum Check (Compounding Arm D `#5593` / `#5598`):** `M5` (`s1/s2 = 1.451`, mean tail `dist = 0.2743`) and `M6` (`s1/s2 = 1.263`, mean tail `dist = 0.2414`) both classify strictly in the **non-Pisot continuous bulk** (`classified_as_non_pisot_bulk=True`).

### 6.1 Domain-Valid R5 Controls (`4/4` Real Verifiers)

| Control | Status | Real Verifier Outcome |
| :--- | :--- | :--- |
| `R5_non_pisot_collapse` | `PASS` | real separation-radius verifier confirms collapse for Salem, Perron, and pi |
| `R5_periodic_crystal_phason_null` | `PASS` | envelope_delta == 0.0 and newton_fd_delta == 0.0 on real nonlinear Kirchhoff solver |
| `R5_rational_angle_control` | `PASS` | T_3(1) = -2, T_6(1) = 2 (finite order) vs den(T_n(2/3)) = 3^n, den(T_n(6/5)) = 5^n (n=1..20) |
| `R5_riccati_linearizable` | `PASS` | Airy-Riccati Cole-Hopf match (46 orders, max|phi^(2..7)|=0/1, Hankel-2=0 vs Painleve I nonzero) + ODE-derived Euler Borel pole xi=-1/1 res=1/1 (lam=0 forcing=0/1, lam=1 non-vacuity forcing=267295680/1) |

### 6.2 `KG_C6` Verification Scope & In-Script R4 / Workspace Hygiene Evidence

- **Gate Scope:** `in_script_plus_external_cli` (`in_script_passed=True`; top-level `gate_verification_scope.mode=in_script_plus_external_cli`).
- **In-Script AST & Hygiene Checks:** `bare_assert_count=0`, `shell_true_count=0`, `pycache_or_pyc_count=0`, `lake_dir_present=False`, `crlf_file_count=0`, `elf_binary_count=0`, `weight_file_count=0`, `anchors_verified=True`.
- **Required External CLI Gates (Verified Outside Script, Never Self-Claimed Here):** `python3 -I -B arm_c_verify.py --check, python3 -I -O -B arm_c_verify.py --check, python3 -I -B -W error arm_c_verify.py --check, aletheia audit-check arm_c_pisot_period --safety-scan --include-host-hygiene --lean-audit --allow-project-import TrigCReal, independent_blinded_external_cli_confirmation_audit, cross_arm_handoff_receipt`.
