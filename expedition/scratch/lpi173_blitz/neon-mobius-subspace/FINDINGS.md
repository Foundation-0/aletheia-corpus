# FINDINGS — neon-mobius-subspace (LPI-173 Blitz)
- **Workspace:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-mobius-subspace/`
- **Toolchain:** Lean v4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`); upstream `abc-lean` `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`; `/tmp/lpi173_neon-mobius-subspace_olean` deleted.
- **Verification:** 3 original Lean modules (2,126L, **35/35 public theorems**), `lean -DwarningAsError=true` PASS, `leanchecker -v` replay PASS on all 3, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, 0 forbidden tokens (`sorry/admit/axiom/native_decide/unsafe`); exact-Q Python oracle `3x R4` PASS (`ORACLE_PASS module1=328 module2=84 module3=192 total=604`, 0 bare asserts, 0 floats).
- **Status Summary:** 2 of 3 `FALSE_BEDROCK_SUSPECT` frontiers fully CRACKED (Targets 2 & 3, Law-4 `N2`); Target 1 (unilateral Case-4 `PGL2`) honestly BOUNDED (`N1/N2`) with bivariate + cross-ratio + two-step sharp expansion proved and 3 kernel-verified T4 obstructions certifying the genuine single-place barrier.

## Headline Theorems (Verbatim Formulas)
1. **[N2] Geometric-Mean Volume Engine & Exact `h - h(h-1)/(2(n+1))` Exponent** (`SharpIteratedExpansion.lean`, 9 thms):
   - `lt_card_affine_or_lt_card_mul_volume`: `(#A * #B) * (#A * #B * #C)^(-(1/(3*(n+1)))) < #(affineImage rho A B) ∨ (#A * #C) * (#A * #B * #C)^(-(1/(3*(n+1)))) < #(A * C)` at unchanged threshold `tower 9 (700*(n+1) + finrank Q F) <= #A * #B * #C`.
   - `iterated_shifted_products_sharp_large` / `strict_improvement`: for `h >= 2`, `(#X)^(h - h*(h-1)/(2*(n+1))) <= max (#((X+d)^h)) (#(X^h))`, strictly beating `h - (h-1)^2/(n+1)` for all `h >= 3`; extended to two non-proportional affine maps (`iterated_two_affine_sharp_large`).
   - `rational_bivariate_expansion` & `full_pgl2_bivariate_expansion`: `c * (#A)^(2 - eps) <= max (#(A*A)) #(image2 (fun a y => P1(y)/Q1(y)*a + P2(y)/Q2(y)) A A_reg)` uniform in all coefficients, covering all 4 `PGL2(F)` cases.
   - Negative control (T4) `max_budget_two_sequence_obstruction`: max-budget game at `h = 3` hits `3 - 4*eps + 2*eps^2 < 3 - 3*eps` (`0 < eps < 1/2`), proving the volume upgrade is load-bearing.
2. **[N2] Stratified Subspace-Theorem Descent, Unconditional Browkin-Brzezinski Stratum & Northcott Finiteness** (`StratifiedSubspaceDescent.lean`, 15 thms):
   - `exceptional_locus_finite_cover` / `single_hypersurface`: finite cover of `<= 2^((E+2)*(E+1)^(m-1))` hypersurfaces and single nonzero integer polynomial `Q` of size `<= 2^((E+2)*(E+1)^(m-1) + E)` vanishing on all `HasRelationOfSize E` points.
   - `stratified_hyperplane_descent` & `stratum_zero_finite`: recursive stratification `0 <= r <= m-1` via monotone `stratumLadder` delivering simultaneous `1 + 1/(B-1)` bound on `r = m-1`, `r`-frame of stratum-tangent `LogJacobiansLE` vectors on `1 <= r <= m-1`, and finite bounded-height Stratum 0.
   - `browkin_brzezinski_stratum_unconditional`: on `(x 2 / x 3)^2 = 4*(x 1 / x 3)` over every number field `K`, `(1 - 1/B)*logHeight(x)/[K:Q] <= 2*truncatedCount(orderPrimes x) + 2*log(rootDiscr K) + 4*E(K,B) + 6*log 2` with ZERO relation exclusions, matching lower bound `2*log rad - 2*log 2`.
   - `generic_diagonal_hypersurface_finite` (all `N > m+1`, incl. `N = 5, 6, 8`) & `generic_fermat_catalan_int_finite` (all `sum 1/p_i < 1`, incl. primitive integer `(4, 5, 6, 7)`): explicit finiteness outside `Q = 0`.
3. **[N1/N2] Full `PGL2` Case-4 Cross-Ratio Rigidity, Two-Step Sharp Expansion & Single-Place Obstructions** (`MobiusCrossRatioRigidity.lean`, 11 thms):
   - `mobius_case4_normal_form` (`phi_u(x) = (x+u)/(x+1)`), `mobius_four_point_cross_ratio_rigidity` (`CR(z0,z1;z2,z3) = CR(b0,b1;b2,b3)`), `mobius_three_point_pole_recovery` (`CR(b0,b1;b2,d) = (z0-z2)/(z1-z2)`), `mobius_involution_symmetry` (`phi_u(u/a) = u/phi_u(a)`), and `full_pgl2_two_step_sharp_large` (sharp `h - h(h-1)/(2(n+1))` on both transitions `(A, Z)` and `(Z, Y)` via `Z = (A \ {-delta/gamma}) + delta/gamma`).
   - Honest boundary (unilateral `max(|A*A|, |phi(A)*phi(A)|) >= c|A|^(2-eps)` remains OPEN for single-place `SlopeClustering`): 3 kernel-verified T4 obstructions — `case4_two_branch_entropy_obstruction` (exact `k=2` `HidesEntropy` with unbounded spread + `mobius_slope_involution_invariance`), `case4_monomial_annulus_flattening` (`u=2^(3k), a in [2^k,2^(2k)]` flattens `phi_u` to `u/a` within `2/2^k`), `case4_exponential_quantile_rigidity` (`2^j` isolated in radius `2^(j-1)`).

## Deliverables & SHA-256 Receipts
- `SharpIteratedExpansion.lean`: `dfb29c44d304dc4dafdb3361493115c9bffad0133845d6604193073fd727fad2`
- `StratifiedSubspaceDescent.lean`: `dc7c19b01a132367d0f3978d1b78ba697ac1bdd90788b9acc07068dd1e944ece`
- `MobiusCrossRatioRigidity.lean`: `9475deace299b274efc37782e63e274ed2dffddb58ab9d662f2d0ad27fc84d0b`
- `oracle_neon_mobius_subspace.py`: `7a565ba7800af94024005e4411fc03b30a950b39a96cf5236c502a03df101b9c`
- `verify_all.sh`: `03196cba3d04664befbb5f0769b559035ab174f2c8591b003eb322fdb8b56f5c` | `verify_all.log`: `c38c37addc99cd033994301f569c84a35cb91d0b83bc8765864597f0fd33a80c`
- `REPORT.md`: `b15ef2f281514bd01e2f602279579fbe1dd2769b7f8ae7aaf1d6b4cb1c9216e6` | `HEADLINER_ENTRIES.json`: `8fe199b2491c4de2608d48de8ff6da296c1ecb6040b11d463d5d8169cd2b3873`
