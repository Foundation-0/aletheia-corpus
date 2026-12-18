# Verified Claims Ledger — `erdos-142-tier3-periodic-lifts-lean4`

This document classifies every claim in this repository by verification boundary.

## 1. Machine-Checked Lean 4.35.0 Kernel Claims (`[propext, Quot.sound]`, zero Mathlib, zero `sorry`)
Verified in `PalomarSolution` / `Solution` / `VerifyAxioms`:
1. **`t1_k5_k6_distance_weight_and_period2` (`Tier3Periodic.K5K6DistanceWeight`):**
   - `unique_rep_two_thirds`: unique modular representation on circle interval `(-2s, 2s)` mod `3s` when `|pt| <= s` (`rho_1 = 2/3`).
   - `rho2_quarter_exact_real_quadratic`: `Δ³ y = 0` mod `4s` implies `q = 0` on `[0, s)` (`rho_2 = 1/4`, `k >= 4`).
   - `period2_square_average_identity`: `x_4^2 - 2*x_2^2 + x_0^2 = 8*b^2` and moving-average binomial `(x_0^2 + 2*x_1^2 + x_2^2) - 2*(x_1^2 + 2*x_2^2 + x_3^2) + (x_2^2 + 2*x_3^2 + x_4^2) = 8*b^2` for all period-2 AP perturbations `x_i = a + i*b + (-1)^i * u_0`.
2. **`t2_k7_all_626_polygons_and_quad_cert` (`Tier3Periodic.K7PolygonCert`, `K7QuadAndThin`):**
   - `seven_row_neutrality`: all 10 columns of Lewis's Stage-1 table `SEVEN` (`B=12, a=9, M=6, rho_1=3/4`) sum to `0`.
   - `seven_critical_complete` & `seven_midpoints_exact`: all 13 Farey critical points `{i/j : 1 <= j <= 6}` strictly cover `[0,1]` with reduced midpoints across all 12 chambers.
   - `seven_all_626_polygons_certified`: pure-`Nat` kernel verification across all 12 chamber slices covering all 626 polygons (510 nonaffine strictly positive, 116 affine nonnegative).
   - `k7_m4_measure_23_90`, `k7_mod4_congruence_all64`, and `k7_thin_rank_gamma_two_thirds` (`m=4`, `rho_2=23/90`, `gamma=2/3`).
3. **`t3_k7_curvature_and_third_diff_exclusion` (`Tier3Periodic.K7QuadAndThin`):**
   - `quad_curvature_growth` and `k7_odd_curvature_exceeds_one_twelfth` eliminating all nontrivial `k=7, m=4` circle quadratic lifts.
4. **`t4_k8_period2_and_quartic_prop10` (`Tier3Periodic.K8PolynomialAndPeriod2`):**
   - `unique_rep_one_third_quad` (`rho_2 = 1/3`), `prop10_quartic_degree_reduction` (`S(z)^2 - G(z) = -56z^4 + 784z^3 - 3464z^2 + 5040z`), and `prop10_weighted_triple_witness` (`5*S(1) + S(0) = 6*S(2) = -240`).
5. **`t5_structural_barriers_exact` (`Tier3Periodic.StructuralBarriers`):**
   - Original barriers `k6_d4_any_two_elements_form_deg4` (`r_{6,4}(H) = 1` via `(i^2-5i+5)^2`), `area_conservation_2d_disjoint_slices` (`2*(4*delta) + 4*(16 - 2*delta) = 64` + period-4 mod-8 quadratic orbit), `period3_cyclic_shift_zero_sum_k6`, and `lewis_convex_length_barrier_r3` (`2*A_3+1 = 9 > 8`).
6. **`t6_tier3_log_cert_C5_to_C8` & `AdversarialTests` (`Tier3Periodic.Tier3LogCerts`):**
   - Constructive `atanh` Taylor certificates verifying `C_5 = C_6 < 5.017961`, `C_7 < 3.8889861`, `C_8 < 3.2872548` strictly beat prior Lean 4 (`5.37744` / `5.145666`), Candido (`5.6791`), and O'Bryant (`6.0`), with sharp adversarial refutations at `5.017960`, `3.8889860`, and `3.2872547`.

## 2. Independent Zero-Float Python `Fraction` Verification
Both `verify.py` and `verify_independent.py` verify every finite certificate, all 626 polygons / 9,616 vertices / 4,240 checks, Prop 10 polynomial values, logarithm enclosures, and structural barriers cleanly, rejecting 6/6 adversarial negative controls each.

## 3. Unformalized Paper-Level Reductions (Credit: Lewis 2026)
The continuum transition from `(rho_1, rho_2, gamma)` digit blocks to asymptotic `r_k(N)` bounds via high-dimensional sphere volume/carry arguments follows Lewis (2026) at the paper level and is NOT formalized inside Lean 4. Erdős Problem #142 remains OPEN.
