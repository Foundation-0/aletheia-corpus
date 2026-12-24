# Claims Ledger — `PentagonTorus`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomaly #31 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exhaustive order-3 pentagon census over all 3^18 maps: 113 associative ops, 24 S_3 semigroup classes, 266 canon pairs, 198 non-isomorphic classes (198 != 202), 1,115 labeled solutions, orbit partition {1:2, 3:21, 6:175} | Lean 4.35.0 kernel (`PentagonOrder3.dfsFCount_eq_113`..`orbit_size_partition_exact`) | Kernel-proved (5 theorems [] axiom-free) |
| C2 | Exact algebraic sub-class census among the 198 order-3 pentagon classes: 3 bijective, 95 commutative-f, 103 non-commutative-f, 102 right-invariant, 20 simultaneous reverse-pentagon | Lean 4.35.0 kernel (`PentagonOrder3.subclass_census_exact`) | Kernel-proved ([propext]) |
| C3 | Universal coset-lift equivalence alpha(C_m^{box 4}) >= m^2 * pack_4((Z/mZ)^2), row-counting ceiling 4|Q| <= m * floor(m/4), and universal m = 4q + 3 coset-lift defeat vs Hales I_2(m)^2 | Lean 4.35.0 kernel (`TorusPacking.cosetLift_isIndep4_iff`, `pack4_card_le`, `mod3_cosetLift_strictly_beaten`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C4 | Exact universal 4x4 torus packing optimum pack_4((Z/(4q+1)Z)^2) = q^2 + floor(q/4) for ALL q >= 1 across all four mod-16 residue classes, beating I_2(m)^2 for all q >= 4 and certifying C_29^{box 4} >= 42,050 through C_57^{box 4} >= 646,551 | Lean 4.35.0 kernel (`TorusPacking.pack4Opt_isPack4`, `mod1_universal_lower_bound`, `concrete_shannon_capacity_records`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C5 | Independent Python brute-force pentagon census and torus-packing cross-check (m <= 61) | Independent Python oracle (`scripts/verify_pentagon_torus_oracle.py`) | Computationally cross-checked (100% match) |
