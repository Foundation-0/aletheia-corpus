# Claims Ledger — `SuperconstSoS`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #15, #16, #28, #31, and #36 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact all-r crossing reduction B_sharp(r) = 3r^2(r-1) < 8r^3, K_col(r)=r(3r-1)/2, exact 4x4 Vandermonde inverse (row-norm 32,256 vs 6912^2 = 47,775,744), and > 2*10^64x (10^{64.31}x) order-3 c_3 lift to > 5.16*10^-45 + super-constant SoS blindness law | Lean 4.35.0 kernel (`crossing_and_col_counts`, `vandermonde_4x4_exact_inverse`, `c3_lift_over_64_orders` [0 axioms!], `superconst_sos_blindness_law`) | Kernel-proved |
| C2 | Universal quadratic hyperplane blocker inequality yielding zero-search records alpha_7(AG(3,7)) <= 250 (ruling out b=91,92) and alpha_5(AG(4,5)) <= 348 (ruling out b=275,276) | Lean 4.35.0 kernel (`affine_hyperplane_quadratic_blocker_bound`, `ag37_blocker_ge_93`, `ag45_blocker_ge_277`, `blocker_excess_margins` [0 axioms!]) | Kernel-proved |
| C3 | Algebraic group axioms + exponent 4 for order-32 extraspecial E_2+ and E_2- (ZERO axioms!), spectra (1,19,12) vs (1,11,20), distinct right-4-APs 384 vs 640 (5:3 Arf-Witt resonance), and 0 distinct right-5-APs | Lean 4.35.0 kernel (`e2_group_axioms_and_exp4`, `e2_no_distinct_right5AP`, `arf_witt_order32_certified` — ALL ZERO AXIOMS []) | Kernel-proved (zero axioms) |
| C4 | Twisted coset lift (0,0,2,4) achieving forbidden ball |D| = 44 < 48 on both C_27^{box 4} and C_31^{box 4}, plus 3-party NOF transfer of Pillar 17's C_4c < 2.505332603 < 2 sqrt(2) | Lean 4.35.0 kernel (`coset_lift_44_and_nof_record`) | Kernel-proved |
| C5 | Independent Python exact rational verification of all 4 sub-results | Independent Python oracle (`scripts/verify_superconst_sos_ag.py`) | Computationally cross-checked (100% match) |
