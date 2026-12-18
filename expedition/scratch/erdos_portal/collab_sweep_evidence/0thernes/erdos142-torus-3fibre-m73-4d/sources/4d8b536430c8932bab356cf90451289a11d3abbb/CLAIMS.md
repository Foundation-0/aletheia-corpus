# Claims Ledger — `TorusSupermult`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomaly #21 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Universal 3-Torsion Collapse Theorem: on EVERY characteristic-3 odd abelian group (and literally F_3^d for ALL d : Nat), reducible <=> 3-AP-free, proving M(3, d) = cap(F_3^d) universally, plus certified F_3^3 9-cap and elliptic-quadric F_3^4 20-cap | Lean 4.35.0 kernel (`three_torsion_reducible_iff_3ap_free` [0 axioms!], `f3_pow_d_reducible_iff_cap`, `m33_and_m34_exact_caps_certified` [0 axioms!]) | Kernel-proved |
| C2 | Universal Odd-Group Product Supermultiplicativity Theorem: for ANY odd abelian groups G_1, G_2 and reducible A subset G_1, B subset G_2, A x B is reducible, proving M(m, d_1 + d_2) >= M(m, d_1) M(m, d_2) universally | Lean 4.35.0 kernel (`odd_group_product_reducible`) | Kernel-proved |
| C3 | Verified sparse binary trie (`BitTree.get_insert`) + 51-point (17, 16, 18) reducible 3-fibre on F_7^2 x F_3 (51/147 = 17/49 > product 38 by +13, narrowing dossier#4 to [51, 55]) | Lean 4.35.0 kernel (`BitTree.get_insert`, `fibre3_51_reducible_certified` [0 axioms!], `fibre3_51_profile` [0 axioms!]) | Kernel-proved (zero axioms) |
| C4 | Zero-axiom strict 2D/3D/4D supermultiplicativity records: M(5,2)=10>9, M(5,3)>=33>30, M(7,3)>=77>76, M(5,4)>=103>100, M(9,2)>=27>25, M(11,2)>=38>36, M(13,2)>=51>49 | Lean 4.35.0 kernel (`m52_and_m53_strict_supermult`, `m73_strict_supermult_77`, `m54_strict_supermult_103`, `m92_m112_m132_strict_supermult` — ALL ZERO AXIOMS []) | Kernel-proved (zero axioms) |
| C5 | Independent pure-stdlib Python verifier parsing all 10 witness lists directly from Witnesses.lean, verifying both reverse- and forward-peeling orders + adversarial negative controls | Independent Python oracle (`scripts/verify_torus_supermult.py`) | Computationally cross-checked (100% match) |
