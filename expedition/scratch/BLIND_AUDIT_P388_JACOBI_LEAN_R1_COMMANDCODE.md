I've completed a full read and cross-check of all 8 files (3,907 lines). Here is my audit report.

---

# Round-1 Adversarial Audit — `p388_jacobi_dft_lean`

## 1. Verdict & Severity Counts

| | |
|---|---|
| **Verdict** | **PASS** (with one scope discrepancy to fix) |
| **P0** | **0** |
| **P1** | **1** |
| **P2** | **6** |

No mathematical unsoundness, wrong formula, vacuous proof, forbidden axiom, security hazard, or false empirical headline was found. The Lean formalization is genuinely pure-`Init`, kernel-checkable, and the Python oracles are independent and correct. All numeric report↔JSON↔code claims reconcile.

---

## 2. Enumerated Findings

### P1-1 — `cot_sq_full_sum_identity` / `csc_sq_vieta_exact` / `cot_pow4_newton_exact` / `csc_pow4_newton_exact` do **not** prove the trigonometric closed forms attributed to them

- **Where:** `REPORT.md:64-65`; also Lean docstrings `JacobiDoubling.lean:1470-1471, 1480-1482, 1581-1582`.
- **Evidence:**
  - REPORT: `` `cot_sq_full_sum_identity` (∑ cot² = (n-1)(n-2)/3) … `csc_sq_vieta_exact` (∑ csc² = (n²-1)/3) … `csc_pow4_newton_exact` (∑ csc⁴ = (n²-1)(n²+11)/45)``
  - Actual theorem statements are *purely combinatorial* binomial identities, e.g. `csc_sq_vieta_exact`: `6 * ((m:Int)*n + C(n,3)) = n*(sq n - 1)`, `csc_pow4_newton_exact`: `90*(m*n² + 2n*C(n,3) + (C(n,3)² - 2n*C(n,5))) = n²(n²-1)(n²+11)`.
- **Mechanism/impact:** These are true and correctly proven algebraic identities, but the *root-placement* step — that `{cot²(πk/n) : k}` are exactly the roots of the polynomial whose elementary symmetric sums are the `C(n,2j+1)` coefficients — is **not** formalized in Lean (it needs real/complex analysis, absent from pure `Init`). The trig results are verified only numerically in Python (§2.4). The report therefore attributes trig-sum theorems to Lean that Lean does not state.
- **Fix:** Reword §1.3 to "cleared-denominator binomial Vieta/Newton identities encoding the cot/csc sums", and state explicitly that the root-placement (trig) link is Python-verified, not Lean-formalized. (The `oddChar_B3_identity` theorem is a *bona fide* generalized-Bernoulli integer identity and is correctly named; only the "L(3,χ) 40-digit" part is Python-only — that part is already scoped to §2.4.)

### P2-1 — `verify_report_parity` checks token *existence*, not structural/positional parity

- **Where:** `verify_jacobi_dft.py:1199-1201`.
- **Evidence:** every check is `require(tok in report_text, ...)` against a flat list of strings. Two swapped table rows/cells (each still present) would pass.
- **Impact:** The checker is weaker than "programmatic report parity" implies; the *current* REPORT↔JSON data does match (I verified all cells manually), so no actual parity is broken.
- **Fix:** Parse the Markdown tables and compare cell-by-cell (row index + column), not substring membership.

### P2-2 — "exact birational equivalence" is overstated; `jacobi_to_weierstrass_cubic` is a tautological cleared identity

- **Where:** `REPORT.md:47`; `JacobiDoubling.lean:810-818`.
- **Evidence:** `jacobi_to_weierstrass_cubic` proves `sq(2T) = 2T·((y+1)² - x⁴)` with `T=y+1+a·x²`, which reduces (given the curve equation) to `sq(2T)=2T·2T`. `weierstrass_cubic_to_jacobi` proves the inverse map lands on `E_a`. Neither theorem establishes that the two maps are mutual inverses (birationality); the round-trip is only Python-verified (`verify_jacobi_dft.py:545-554`).
- **Fix:** Say "forward and inverse rational maps (cleared of denominators)" rather than "birational equivalence", or add the round-trip theorem.

### P2-3 — `multiBase_hazard_lt_half` proves the cleared form, not the named fraction

- **Where:** `JacobiDoubling.lean:1080-1082`; `REPORT.md:58`.
- **Evidence:** statement is `0 ≤ 2*(K-1) ∧ 2*(K-1) < 2*K`, i.e. the denominator-cleared equivalent of `(K-1)/(2K) < 1/2` (mathematically equivalent for `K≥1`, but the name/docstring imply a rational inequality).
- **Fix:** Adjust docstring to note it's the cleared-denominator form.

### P2-4 — "40-digit certified" relies on 3-way empirical agreement, not a rigorous remainder bound

- **Where:** `REPORT.md:129`; `verify_jacobi_dft.py:932-966`.
- **Evidence:** The Euler-Maclaurin Hurwitz-zeta series uses `M=120, K=26` but establishes no explicit remainder bound; the "certification" is that three independent methods agree to `<1e-45`. The report does disclose "3-way identical", so the math is credible, but "certified" is slightly strong.
- **Fix:** Rephrase to "empirically certified by 3-way 40-digit agreement".

### P2-5 — `cot_sq_full_sum_identity` is a trivial algebraic restatement of `cot_vieta_e1_exact`

- **Where:** `JacobiDoubling.lean:1471-1478`.
- **Evidence:** its proof is `rw [h6]; exact h` where `h := cot_vieta_e1_exact m`; it is just `3·(2·C(n,3)) = 6·C(n,3)`.
- **Impact:** Weak but correct; no falsehood.

### P2-6 — Confusing wording "zero divisions, zero finite-field sampling"

- **Where:** `REPORT.md:38`.
- **Evidence:** "… proved unconditionally for all `a,X,Y,Z,XX,ZZ:Int` (including `a=0`, zero divisions, zero finite-field sampling)". The theorems are cleared-denominator and contain no division at all, so "zero divisions" is garbled.
- **Fix:** Reword to "zero denominators / degenerate `Z`-cases, and no finite-field sampling."

---

## 3. Lean Theorem Verification Matrix (90/90 public theorems, 1-to-1 with `VerifyAxioms.lean`)

All 90 public `theorem`s in `JacobiDoubling.lean` appear exactly once in `VerifyAxioms.lean`; there are no extras and no missing entries. No `private` theorem (18 of them) contains `sorry`/`admit`/`axiom`; no `def` hides an assumption.

| Section | # | Theorems | Soundness / Non-vacuity verdict |
|---|---|---|---|
| 1 (ring/mod helpers) | 12 | `sq_def, sq_neg, sq_mul, sq_add, sq_sub, sq_add_sub_sq_sub, diff_sq_eq_four_mul, pow4_mul, pow4_neg, sq_two_mul, sq_four_mul, sq_emod` | Sound, unconditional over `Int`. |
| 2 (Jacobi quartic `0M+8S`) | 32 | `onCurve_idJ, extValid_idExt, onCurve_ord2J, extValid_ord2Ext, onCurve_negJ, extValid_negExt, onCurve_scaleJ, extValid_scaleExt, projEq_scaleJ_left, dblCanon_onCurve, dblCanon_Y_alt, dblCanon_Y_sq_decomp, dbl0M8S_eq_scale4_dblCanon, dbl0M8S_extValid, dbl0M8S_projEq_dblCanon, dbl0M8S_affine_equiv, dbl0M8S_idExt, dbl0M8S_idExt_projEq, dbl0M8S_ord2Ext, dbl0M8S_ord2Ext_projEq, dblCanon_negJ, dbl0M8S_negExt, dblCanon_scaleJ, dbl0M8S_scaleExt, dbl0M8S_sign_mutation_fails, addCanon_comm, addCanon_self_eq_dblCanon, addCanon_id_right, addCanon_id_left, addCanon_neg_cancel, jacobi_to_weierstrass_cubic, weierstrass_cubic_to_jacobi` | Sound. `dbl0M8S = scaleJ 4 ∘ dblCanon` verified algebraically (W2=2Y², X3=8XYZ=4·X_canon, Z3=4·Z_canon, Y3=16·Y_canon all correct). `dbl0M8S_sign_mutation_fails` is a genuine Lean-side negative control (numeric witness re-derived: `89109414144 ≠ 1637335296`). `jacobi_to_weierstrass_cubic` is tautological-cleared but true (see P2-2). |
| 3 (Weber-8 & multi-base) | 13 | `cm_norm_twist_product, cm_norm_twist_product_Dv2, weber8_parity, weber8_div8_v_and_t_mod4, weber8_mod16_divisibility, weber8_twist_other_mod16, weber8_product_div64, weber8_mod64_v_div16, weber8_mod64_v_mod16_eq8_exact_v2, weber8_sharpness_D_mod8_eq3, multiBase_hazard_monotone, multiBase_hazard_lt_half, multiBase_speedup_strict` | Sound. Congruence refinements (`8|v`, `t≡2 mod4`, `16|M_±`, `64|M_−M_+`, `v_2(M_±)=4` for `v≡8 mod16`) re-verified independently; `sq_emod_64_eq_17` (x²≡17 mod64 ⇒ x≡7,9 mod16) is correct. `weber8_sharpness` witness `(n,t,D,v)=(1,1,3,1)` correct. |
| 4 (Vieta/Newton) | 8 | `polyMulLin_coeff_zero, polyMulLin_coeff_succ, polyFromRoots_vieta_full, newton_p1, newton_p2, newton_p3, shifted_sum_p1, shifted_sum_p2` | Sound. `polyMulLin`/`polyCoeff`/`elemSym`/`powerSum` definitions verified; Vieta and Newton p1–p3 correct. |
| 5 (choose & cot/csc identities) | 11 | `choose_1..choose_5, cot_vieta_e1_exact, cot_sq_full_sum_identity, csc_sq_vieta_exact, cot_vieta_e2_exact, cot_pow4_newton_exact, csc_pow4_newton_exact` | Sound as *binomial* identities; `choose_k` Pascal recursion correct; the `90·(...)` and `n²(n²-1)(n²+11)` algebra checks out. (Trig interpretation over-attributed — P1-1.) |
| 6 (odd Dirichlet/Bernoulli) | 14 | `sumPos_add, sumPos_sub, sumPos_mul_left, sumPos_congr, sumPos_rev, oddChar_S0_eq_zero, oddChar_S2_eq_p_S1, oddChar_B3_identity, oddChar_B3_div6, dirichlet_B3_witness_p3/p7/p11/p19/p23` | Sound. `S2=pS1`, `B3 = 2(S3−p²S1)`, and `6 | (S3−p²S1)` for `p` coprime to 6 re-verified (note `oddChar_B3_div6` is provable for *any* `χ`, not only odd `χ` — a stronger, correct statement). Witness values `(−1,2), (−7,48), (−11,198), (−19,1254), (−69,3312)` match `legendreP`/`powMod` definitions. |

**Axiom hygiene:** grep confirms **zero** occurrences of `sorry/admit/axiom/opaque/unsafe/implemented_by/native_decide/Classical.choice/Float/Lean.ofReduceBool/Lean.trustCompiler` (only "Classical"/"squaring" appear in comments). The only tactics are core (`rfl, rw, change, omega, ac_rfl, cases, induction, intro, exact, unfold, split, by_cases, congr, conv, refine, apply`); no `simp/ring/norm_num/linarith/decide` (the 5 grep hits were the substring "ring" inside "squaring"). `lakefile.toml` targets and `lake-manifest.json` `packages: []` confirm zero external dependencies. The reported axiom *counts* (6×`[]`, 27×`[propext]`, 57×`[propext, Quot.sound]`) are self-consistent — the 6 `[]` are `sq_def` + the 5 `dirichlet_B3_witness_p*` (all `rfl`-reduced) — and `propext`/`Quot.sound` are the benign core axioms; I could not re-run `#print axioms`/`leanchecker` in read-only mode, but no forbidden axiom is present in source.

---

## 4. Python Oracle & REPORT/results.json Cross-Check Summary

**Op-count audit (`0M+8S`)** — PASS. `dbl_0m8s_kernel` has exactly 8 `sq_op` calls (targets `XX, ZZ, X+Z, E, E+Y, X3, Z3, E2`), 3 curve-const `D` (`a*E2, a*XX3, c_a*E4`), 4 small-int shifts (`2*(U+V), 2*F, 2*E2, 4*(V-U)`), 11 add/sub, 0 forbidden, 0 `M`. Both static AST and dynamic `_TrackedVal` tape agree; `_r5_1m7s_bad_kernel` correctly yields `M=1, S=7`. The `c_a = 8(1-a²)` precomputation and small-const-as-shift conventions are disclosed (not hidden). Dynamic sample `(1,39)` on `F_101, a=2` verified (`39²≡6≡x⁴+2a x²+1 mod101`).

**Finite-field & exact-ℚ Jacobi oracle** — PASS. `fp_on_curve`/`fp_dbl_canon_projective`/`fp_dbl_canon_affine`/`fp_add_canon_projective`/`fp_dbl_0m8s`/`fp_proj_eq` are independent of Lean and correct; identity/2-torsion collapse, `Z'=0` 4-torsion, `a=0`, and non-singularity (`a²≠1`) all handled. All 5 R5 mutants detected (`R5_SIGN_FLIP_Z3` correctly shows 0 curve failures but 64 affine failures because `(X,Y,-Z)` stays on-curve). Exact-ℚ seeds re-derived exactly (`a=4,x=2,y=7→(-28/15,1441/225)`; `a=13,x=2,y=11→(-44/15,3889/225)`; `a=13/6,x=4/3,y=31/9→(-744/175,617089/30625)`). Totals `40 / 2392 / 112 / 9568 / 2312 / 5072` all reconcile (proj = 4×affine per prime ✓).

**Weber-8 & multi-base oracle** — PASS. Grid `n≤16385 (n≡1 mod16), D≤127 (D≡7 mod8)` → 1676 solutions; mod-64 branches 176/242; `secp256k1` order hex is the standard value with `n mod 64 = 1` (last byte `0x41`); D≡3 mod8 counterexamples = 61; hazard `K163 → 81/163` (reduced from 162/326) correct.

**Vieta & Dirichlet oracle** — PASS. `dec_pi` (Machin), `dec_sin_cos` (Taylor), `exact_bernoulli_even` (Akiyama-Tanigawa, verified `B_0=1,B_1=1/2,B_2=1/6`), `legendre_symbol` all correct. Euler-Maclaurin integral/endpoint/Bernoulli coefficient `B_{2k}(2k+1)/2·p^{2k-1}/u^{2k+2}` derivation verified. Three oracles (closed-form `R_3(p)π³/√p`, Hurwitz-ζ series, `cot·csc²` trig sum) agree to `<1e-45`; all 40-digit strings and `R_3` values in `results.json` match `REPORT.md` exactly (p=3: `4/81`→`0.8840238117500798567430579168710118077479` ✓ … p=23: `96/529`→`1.1732789016107538567118591344833475065741` ✓). Vieta rows (`2/3, 8/3, 32/9` … `154, 176, 6336`) match. Short-Weierstrass collinearity 403 checks, p=7 sign-flip negative control `|ΔL|>0.1` — both correct.

**JSON/security/hygiene** — PASS (minor P2-1 noted). `read_utf8_nofollow` (O_NOFOLLOW/regular-file/CR-reject), `write_utf8_atomic` (O_EXCL+fsync+rename), `canonical_json_bytes` (`allow_nan=False`), `strict_json_loads` (dup-key + NaN/Infinity rejection) are sound. Third-party imports blocked (`torch/numpy/scipy` absent). Bare `assert` absent (uses `require`). `REPORT.md` ↔ `results.json` numeric parity is **fully correct**; the canonical SHA `e2317860…` appears consistently (2× in REPORT, 1× in JSON) though it cannot be recomputed read-only.

---

**Bottom line:** The submission is mathematically and empirically sound with **0 P0 issues**. The single P1 is a documentation/scope overclaim (Lean attributed for trig identities it encodes but does not literally prove); the remaining items are minor hardening/wordng nits.
