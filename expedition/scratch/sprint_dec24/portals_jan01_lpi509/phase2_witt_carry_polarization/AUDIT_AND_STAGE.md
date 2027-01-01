# Phase-2 Formalization & Verification Receipt: Fixed-Characteristic-`p` Walsh Triple-Lock Bundle (`W_2` Witt-Carry, Multilinear Polarization Rank, Centralizer No-Go, Witt-Length Conservation)

- **Source Discovery Map:** `portals_jan01_lpi509/DISCOVERY_MAP_PHASE1_DIVIDED_POWER_INVERSION.md` (`666d607a72c0`)
- **Stage Directory:** `portals_jan01_lpi509/phase2_witt_carry_polarization/`
- **Target Repo:** `Foundation-0/math0` PR #11 (standalone pure-`Init` follow-up to `Foundation-0/math0#667`)
- **Verdict:** **`READY_TO_STAGE_MATH0_PR`** (0 Grok, 0 Astra, 0 Mathlib, NO live `git push`/`gh`)

---

## 1. Standalone Pure-`Init` Lean 4.37.1 Formalization (`WittCarryPolarizationCore.lean`)

- **Stats:** `3,697` lines, **66 top-level public theorems** (`129` total public theorems including `CR`/`FLD` algebra infrastructure), zero external imports, zero custom syntax/notation escapes, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- **Pillar (a) — Exact `W_2(F_p)` Witt-Carry Block-Merge Homomorphism & Universal Upper Bounds:**
  - `euclid_lemma`, `prime_dvd_fact_iff`, `prime_dvd_choose`, `witt_carry_coeff_identity`, `exists_mod_inv_of_prime`, `wilson_theorem`, `witt_carry_ring_unit`, `witt_carry_poly_integral`.
  - `divPow_zero`, `divPow_one`, `divPow_gt_len`, `divPow_append`, `sum_pow_eq_fact_mul_divPow`, `genSum_pow_prime_zero`, `witt_carry_block_merge`, `w2_block_homomorphism`.
  - `perm_col_add`, `perm_col_smul`, `perm_col_zero`, `perm_col_listSum`, `perm_two_type_eq_fact_coeffXY`, `perm_const_cols`.
  - `splitsWittCarry_char2`, `splitsWittCarry_char3`, `hasMultilinearRep_of_splitsWittCarry` (`M_K(p, a) <= ceil(a/(p-1)) - 1`), `hasMultilinearRep_char2_tight` (`M_K(2, a) <= a / 2`), `hasMultilinearRep_char3_a6` (`M = 1`), `hasMultilinearRep_char3_merge`, `hasMultilinearRep_char3_a7` (`M = 2`), `hasMultilinearRep_char3_a12` (`M = 3`), `hasMultilinearRep_char3_block6_ub` (`M_K(3, 6m) <= 2m - 1`).
- **Pillar (b) — Universal Field-Independent Multilinear Polarization Lower Bounds:**
  - `linIndep_length_le_dim`, `exists_basis_of_subset` (pure-`Init` Steinitz dimension bound and greedy basis extraction over arbitrary fields `K`).
  - `multilinear_lb_char2`, `exact_multilinear_rank_char2` (`M_K(2, a) = a / 2` over every char-2 field `K`).
  - `multilinear_lb_odd_char`, `multilinear_lb_odd_char_ceil` (`a <= p * (p - 1) * M` over every field `K` with `CharP K p` and `p >= 3`, including `F_p_bar`).
  - `exact_multilinear_rank_char3_a6` (`M_K(3, 6) = 1`), `exact_multilinear_rank_char3_a7` (`M_K(3, 7) = 2`), `multilinear_rank_theta_char3` (`m <= M_K(3, 6m) <= 2m - 1`).
- **Pillar (c) — Jordan-Splitting Centralizer No-Go (`p = 2` and `p = 3`):**
  - `jordan_centralizer_witness_p2`, `no_function_recovers_divpow_p2` (`4 x 4` involution `G_2` over `F_2`: `G_2^2 = I`, `G_2 D_- = D_- G_2`, `D_-' = D_-`, `(D_-')^{[2]}(0,3) = 0 != 1 = D_-^{[2]}(0,3)`).
  - `jordan_centralizer_p3_involution`, `jordan_centralizer_p3_sqzero_comm`, `jordan_centralizer_witness_p3`, `no_function_recovers_divpow_p3` (`8 x 8` involution `G_3` over `F_3`: preserves both `D_-' = D_-` and `(D_-')^{[2]} = D_-^{[2]}` while breaking `(D_-')^{[3]}(0,7) = 0 != 1 = D_-^{[3]}(0,7)`).
- **Pillar (d) — Witt-Length Conservation Law (`p`-Adic Morgenstern Twin):**
  - `legendre_exact_identity`, `vpFact_ge_div_p`, `vpFact_exact_valuation`, `witt_lift_precision_lb` (`1 + v_p(s!) <= e`), `witt_length_conservation_exact`, `witt_length_conservation_chebyshev` (`a < p * (s * e)` and sharp `(p - 1)` Legendre bound at `s = isqrt(a) + 1`), `witt_length_conservation_full_band` (`u = uBand a`).
  - **Honest Scope Boundary:** This triple-lock bundle closes single-ladder Taylor/Horner, direct divided-power/multilinear polarization, and `W_e(F_p)` Witt-lifting rescues of Bebel-Alman in fixed characteristic `p`. Arbitrary non-Taylor `F_p`-linear circuits for `H_n` remain explicitly **OPEN**.

---

## 2. Verification Receipts & SHA-256

| Artifact / Gate | Details | Result / SHA-256 |
|---|---|---|
| `WittCarryPolarizationCore.lean` | `lean -DwarningAsError=true -M 2048 -j 1` (`12.69s`) + `leanchecker --fresh` (`45.97s`) | **RC=0**, `a6bc5a8ea960` |
| `check_axioms.lean` | `66/66` top-level public theorems checked (`NON_STD_AXIOMS=0`) | **RC=0**, `f6cc91d3a89c` |
| `uncached_axiom_audit.lean` | Both `uncached-safe-data-only` AND `--compare-lean-cache --fail-on-cache-bug` | **RC=0**, `policy_violations=0 cache_underreports=0 kernel_closure_extras=0` |
| `verify_witt_carry_polarization.py` | Pure stdlib `int`/`Fraction`, `0` bare asserts, 3-mode parity (`-I -B` / `-I -O -B` / `-I -B -W error`), 5 suites | **RC=0**, script `9ad918263299`, JSON `e91b8f5e92a3`, payload `ac241131de29` |
| `SHA256SUMS.txt` & `aletheia audit-check` | `--safety-scan --include-host-hygiene --lean-audit --scripts` (`.olean` cleaned) | **3/3 OK**, **PASS** (`lean_findings=0`, `safety_findings=0`, `r4=1/1`) |
