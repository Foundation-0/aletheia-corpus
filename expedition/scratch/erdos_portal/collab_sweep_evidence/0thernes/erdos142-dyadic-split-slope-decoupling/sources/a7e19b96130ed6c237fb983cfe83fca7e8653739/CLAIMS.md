# Claims Ledger — `SplitDecoupling`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #05, #14, and #25 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact sharp improvement of the three-part dyadic split charge slope from 7 to 34/5 = 6.8 using l <= 4/5, with exact tight vertices (3/5, 1/5, 1, 4/5) and (0, 4/5, 2/5, 4/5) and universal telescoping bound <= 9/5 + (34/5)*Delta | Lean 4.35.0 kernel (`ImprovedCharge.charge_bound_34_5`..`dyadic_split_telescoping_34_5`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C2 | Full-axiom sharpness of b <= 1 (Three.cap): for ALL M >= 1, rPeriodic M satisfies positivity, monotonicity, subadditivity, full tight gluing glue_tight, strict 4/3 doubling (> 160/137), zero doubling loss at m = 3M, and exact saturation b = 1 | Lean 4.35.0 kernel (`ImprovedCharge.b_le_1_sharpness_countermodel`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C3 | Complete local-vs.-global decoupling quartet: triangular weight 52 > 47 (k=3, n=9), prefix poisoning 22 < 23 (k=9, N=17->26), submultiplicativity failure r_3(9)=5 > 4=r_3(3)^2 & L-cut bounce 68/3 < 24, and universal strong-doubling subadditive ramp2 | Lean 4.35.0 kernel (`DecouplingQuartet.triangular_weight_decoupling_n9`..`r3_small_exact_and_curvature`) | Kernel-proved (3 theorems zero Classical.choice) |
| C4 | Independent exact rational & exhaustive subset cross-check of all bounds and witnesses | Independent Python oracle (`scripts/verify_split_decoupling_oracle.py`) | Computationally cross-checked (100% match) |
