# Claims Ledger — `LogConcavityLeeYang`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomaly #23 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact polynomial-convolution bridge and Vieta-Newton identity 2(c1^2 - c0 c2) = c0^2 (S1^2 + S2) | Lean 4.35.0 kernel (`factorPoly_top3_exact`, `factorTop3_vieta_exact`) | Kernel-proved |
| C2 | Universal Lee-Yang 2pi/3 Sector Theorem (all roots in |arg| >= 2pi/3 => top log-concavity) and contrapositive unconditional escape + exact tan^2(pi/3) = 3 sharpness + 90-deg 2x inequality | Lean 4.35.0 kernel (`sector_2pi3_implies_top_logconcave`, `top_logconcavity_failure_forces_sector_escape`, `sector_2pi3_sharp`, `sector_pi2_implies_2x_logconcave`) | Kernel-proved |
| C3 | Exact Product-Healing Law (N=63: m=1..4 FAIL, m=5 HEALS), Spectator-Shift Law (N=63: 0<=k<=82 FAIL, k=83 HEALS), and 2-deletion fragility criterion | Lean 4.35.0 kernel (`product_healing_exact`, `product_healing_threshold_N63`, `spectator_discriminant_shift`, `spectator_preservation_N63`, `unique_maximizer_fragility_iff`) | Kernel-proved |
| C4 | Certified census of all 7 interval failures (N=58,59,63,64,65,74,104) + 10 exact post-100 PASS rows (101..103, 105, 106, 111, 114, 122..124) forcing Lee-Yang sector escape | Lean 4.35.0 kernel (`census_all17_verified` [0 axioms!], `failing_intervals_force_leeyang_escape`) | Kernel-proved |
| C5 | Independent exact Python verification of Vieta identities, product healing, spectator thresholds, and 17-row census | Independent Python oracle (`scripts/verify_logconcavity_leeyang.py`) | Computationally cross-checked (100% match) |
