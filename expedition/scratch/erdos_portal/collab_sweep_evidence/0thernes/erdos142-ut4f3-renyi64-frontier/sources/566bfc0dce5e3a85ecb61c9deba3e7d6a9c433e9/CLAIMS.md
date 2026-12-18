# Claims Ledger — `NilpotentRenyiFrontier`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #04, #12, #15, #16, #25, #32, and #33 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact algebraic construction of order-729 step-3 nilpotent UT_4(F_3), cube law g^3=(0,0,0,0,0,abc mod 3), order spectrum {1:1, 3:512, 9:216}, universal odd-prime exponent dichotomy (p=3 unique with exp=p^2), and FIVE EXACT CAP VALUES: alpha_4=486, alpha_6=alpha_7=alpha_8=567, alpha_9=648 (both lower witnesses AND universal upper bounds over ALL S : UT4F3 -> Bool, ZERO Classical.choice!) | Lean 4.35.0 kernel (`UT4F3Caps.*`, 9 theorems — ALL ZERO Classical.choice!) | Kernel-proved (0 Choice) |
| C2 | Left-translation invariance of right-power 3-APs + exact order-64 bipartite Renyi-2 purity splitting: H_4 (spectrum (1,7,40,16), 3584 3-APs) has purity 31/392 with 31*2^k != 392 for all k (non-integer S_2 ~ 3.66051), vs Twist2 (spectrum (1,7,56,0), 3584 3-APs) with purity 1/8 (S_2 = 3) | Lean 4.35.0 kernel (`left_trans_3ap_iff`, `order64_inverses_and_spectra_match`, `order64_h4_vs_twist2_purity_split` [ALL ZERO AXIOMS!], `h4_purity_not_inv_pow2` [0 Choice!]) | Kernel-proved (0 Choice) |
| C3 | Exact linear phase-tilt gauge invariance of Z_p-clock / XY 3-AP Hamiltonians forcing zero two-point spin correlation <cos(theta_x - theta_y)> = 0 for all beta in R | Lean 4.35.0 kernel (`clock_xy_3ap_gauge_invariant`, 0 Choice!) | Kernel-proved (0 Choice) |
| C4 | Zero-axiom certification of k_{1/2}(N) oscillation witnesses (N=57..61), exact 3-AP saturation plateaus sat_3(16)<=4 and sat_3(24)<=6, and universal pairing-strategy k-AP avoidance theorem | Lean 4.35.0 kernel (`FrontierSubpokes.*`, 3/4 zero axioms []) | Kernel-proved |
| C5 | Independent pure-stdlib Python oracle verifying UT_4(F_3) spectrum/caps (+ negative controls), full unreduced 64x64 Gram purities, exact Z_5-clock partition sum, and k_{1/2}/sat_3 witnesses | Independent Python oracle (`scripts/verify_ut4f3_renyi64.py`) | Computationally cross-checked (100% match) |
