# Claims Ledger — `NonlinearSplitSA3`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #14 and #27 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | 4-piece rational potential phi4 beats linear optimum 34/5 with slope 169/25 = 6.76 (64 modes, 141 segments, 282 degree-3 Bernstein cubics) preserving 9/5 intercept | Lean 4.35.0 kernel (`bernstein3Ok_sound`, `nonlinear_charge_bound_169_25`, `nonlinear_telescoping_169_25`) | Kernel-proved |
| C2 | Universal lower bound C >= 487729/72240 (~6.751509) for EVERY function Phi : Rat -> Rat (arbitrary nonlinear/discontinuous) | Lean 4.35.0 kernel (`universal_nonlinear_lower_bound`, `strict_linear_vs_nonlinear_separation`) | Kernel-proved |
| C3 | Exact all-k Round-2 Sherali-Adams formula R_k = (k-1)(k^2-3k+3)/(k^3-3k^2+5k-2) (k=3: 6/13, k=4: 21/34 correcting Dossier 21/26 by 42/221, k=5: 52/73, k=6: 105/136, k=7: 186/229) | Lean 4.35.0 kernel (`sa2_elimination`, `sa2_saddle_witness`, `sa2_exact_table`, `sa2_strict_mono_int`, `sa2_strictly_below_round0_int`) | Kernel-proved |
| C4 | Pure-kernel symbolic replay of 35-row affine SA_3(H_3) dual proving SA_3(H_3) <= 7776/20165 < 6/13 and 8/21 < 952/2475 < 7776/20165 | Lean 4.35.0 kernel (`upper35_sum_identity`, `sa3_affine_upper_7776_20165`, `sa3_refutation_and_hierarchy_chain`) | Kernel-proved |
| C5 | Independent exact rational verification of all 64 modes, 2-step cycle, all-k SA_2 values, and 35-row SA_3 dual cancellation | Independent Python oracle (`scripts/verify_nonlinear_split_sa3.py`) | Computationally cross-checked (100% match) |
