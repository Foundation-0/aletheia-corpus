# Claims Ledger — `Behrend4cTorus`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #09, #20, #21, and #35 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | New All-Time World Record Behrend 4c constant: lam = 580518347/10^9 => C_4c < 2.505332603, C_nat < 2.085826212, strictly beating 2.505332615 and Alex Gu PR #840 (2.505333822) | Lean 4.35.0 kernel (`CarryExclusion.*`, `Behrend4cNewRecord.*` — ZERO Classical.choice!) + zero-float exact rational Python oracle (`scripts/verify_behrend4c_record.py --controls`, 49,152 nodes, 3/3 adversarial controls rejected) | Kernel-proved transfer (0 Choice) + 0-float exact nodal oracle |
| C2 | Universal Uniform-Measure Bregman Zero-Hessian Trap: on EVERY odd Z/(2h+1)Z and EVERY zero-sum v, delta^2 E_3(u)[v,v] = 0 while delta^2(-H)(u)[v,v] > 0 for all lambda > 0 | Lean 4.35.0 kernel (`bregman_uniform_zero_hessian_trap`, `entropy_hessian_strictly_pos`) | Kernel-proved |
| C3 | Exact 4-AP carry-exclusion laws (double-negative impossible, neg-zero ceiling 5/6, zero-zero quadratic gap 4(w1-w0)^2) and L^p sphere scaling invariance | Lean 4.35.0 kernel (`carry_4ap_double_neg_impossible`, `carry_4ap_neg_zero_ceiling_5_6`, `carry_4ap_zero_zero_height`, `lp_sphere_scaling_invariance`) | Kernel-proved |
| C4 | Universal Exact 1D Reducible Torus Law: M(2h + 1, 1) = h + 1 for every h >= 0 | Lean 4.35.0 kernel (`half_interval_midpoint_reducible`, `reducible_1d_upper_bound`) | Kernel-proved |
