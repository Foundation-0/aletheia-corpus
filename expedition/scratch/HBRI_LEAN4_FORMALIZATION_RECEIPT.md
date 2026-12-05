# HBRI Terminal-End Pure-`Init` Lean `4.36.0` Formalization Receipt (`SOP-22`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `#6771` (`scratch/BRIEF_hbri_lean4_formalize.md`) pulling R3-certified `HBRI` Stage-1 (`PASS`, `P0: 0 | P1: 0`, `verification/reports/AUDIT_HBRI_STAGE1_R3_DEC05.md`, `PY:0de61ca7`, `REPORT:dc32a9c0`) into a standalone Pure-`Init` Lean `4.36.0` formal proof package in `scratch/hbri_lean4/`.
- **Toolchain & Purity:** `leanprover/lean4:v4.36.0` (`0` external packages, `0` Mathlib, `0` imports in `HBRIIntertwiner.lean`, `0` `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`partial`/`elab`/`syntax`/`run_cmd`/`set_option`/`decide`/`native_decide`/`omega`/`simp`/`dsimp`/`Grind`/`BVDecide`/`Float`/`Classical.choice`/`propext`/`Quot.sound`).
- **Axiom Audit (`VerifyAxioms.lean`):** **`299 / 299` theorems (`100%` 1-to-1 coverage) print `does not depend on any axioms` (literal `[]`)**.
- **Repository Isolation:** `repos/aletheia-frontier-specs`, `cartography/*`, and `scratch/platos_key_probe/*` left strictly untouched; `.lake/` build cache removed post-verification (`ELF=0`, `PYCACHE=0`, `0` host path leaks, `0` internal IDs in Lean source comments).

---

## 1. Formalized Theorem Families (`299` Theorems Across `4` Namespaces in `HBRIIntertwiner.lean`)

### Namespace 0 — `HBRICore` (`197 / 197` Literal `[]` Axioms)
- Constructive `Nat` arithmetic/order, Grothendieck-pair `ZPair <-> Int` isomorphism proving the full commutative ordered integral-domain laws of `Int` with literal `[]` axioms, strictly-positive-denominator exact rationals `RatQ` (`num / (denPred + 1)`) with ordered-field laws and sum-of-squares positivity, and parametric indexed vectors/matrices (`QVec`, `QMat`, associativity, transpose-product duality, left-isometric `Q^T Q = I_d` inner-product & Frobenius invariance, and constructive boolean equality soundness `qmatEq_of_qmatEqBool`).

### Theorem Family 1 — `BalancedWhiteningAlignment` (`32 / 32` Literal `[]` Axioms)
1. **Parametric Orthogonal Gauge Invariance (`T1_subspaceCoords_gauge_invariant`, `T1_activeGramian_gauge_invariant`, `T1_whitenedCrossCov_gauge_invariant`, `T1_hbriOperator_gauge_equivariant`, `T1_hbriTransport_gauge_covariant`, `T1_hbriFrobResidual_gauge_invariant`, `T1_hbriReadQuadResidual_gauge_invariant`):**
   Proves over arbitrary dimensions `(dA, mA, dB, mB, rA, rB, r, nCal)` and arbitrary left-isometric gauges `(QA, QB)` (`QA^T QA = I_{dA}`, `QB^T QB = I_{dB}`) that `(Q P)^T (Q Z) = P^T Z`, active Gramians `Sigma_{act}`, balanced-whitened cross-covariance `C_{white}`, Frobenius alignment residual `||T_{HBRI} Z_A - Z_B||_F^2`, and downstream read-observability quadratic residual `(T z_A - z_B)^T Omega_B (T z_A - z_B)` (`Omega_B' = Q_B Omega_B Q_B^T`) are identically invariant (`0` gauge drift).
2. **Donor Read-Null Outlier Annihilation, `HBRI == CCA` Equivalence & Procrustes Reduction (`T1_donor_orthogonal_outlier_invariance`, `T1_hbri_eq_cca_full_read_support`, `T1_hbri_reduces_to_platos_key_isotropic`):**
   Proves any donor perturbation `DeltaA` with `P_A^T DeltaA = 0` leaves `P_A^T (Z_A + DeltaA)`, `Sigma_A`, and `C_{white}` invariant while strictly inflating `||Z_A + DeltaA||_F^2 = ||Z_A||_F^2 + ||DeltaA||_F^2 > ||Z_A||_F^2`; proves exact `T_{HBRI} == T_{CCA}` equivalence when `Pi_{read,B} Z_B = Z_B`; proves exact reduction to scaled Procrustes `s * P_B (U_r V_r^T) P_A^T` under proportional isotropic spectra.
3. **Parametric `2r`-Channel & Constructive `Omega = I_4, r = 2` Sylvester-Hadamard `H_16` Separation (`T1_parametric_2r_canonical_vs_varpca_separation`, `T1_read_null_nuisance_cca_collapse_vs_hbri_recovery`, `T1_omega_i4_r2_hadamard16_witness`):**
   - Parametric proof for all `r >= 1` (`d = 2r`) and arbitrary nonzero marginal scales `sigma_0 .. sigma_{2r-1}` under `Omega_B = I_{2r}`: `||T_{HBRI} - T_{CCA}||_F^2 = 0` vs `||T_{varPCA} - T_{CCA}||_F^2 = 2r > 0` (and under `Omega_B = diag(I_r, 0_r)` read-null nuisance: `Omega_B T_{CCA,r} = 0` vs `Omega_B T_{HBRI,r} = diag(I_r, 0_r)` with `diff = r > 0`).
   - End-to-end `4 x 16` Sylvester-Hadamard `H_16` witness certifying `(1/16) Z_A Z_A^T = (1/16) Z_B Z_B^T = diag(1, 4, 100, 400)`, `C_{white} = diag(1, 15/17, 4/5, 3/5)`, `3/5 < 4/5 < 15/17 < 1`, `1 < 4 < 100 < 400`, `||T_{HBRI} - T_{CCA}||_F^2 = 0`, and `||T_{varPCA} - T_{CCA}||_F^2 = 4`.

### Theorem Family 2 — `CSRSparseEditSoundness` (`42 / 42` Literal `[]` Axioms)
1. **Parametric CSR Operator & 2-Hop Gustavson SpMM Soundness (`T2_csrMatVec_eq_denseMatVec`, `T2_csrCompose2Hop_soundness`):**
   Proves over arbitrary `numNodes` and `ValidCSR numNodes` edge tables that 1-hop `csrMatVec` equals dense adjacency multiplication and 2-hop `csrCompose2Hop` equals iterated `csrMatVec` and dense `(A_{r1} A_{r2} x)_s`.
2. **Parametric COW Edit Soundness & Universal 1-Hop / 2-Hop Zero-Spillover (`T2_csrGraphEdit_preserves_valid`, `T2_csrGraphEdit_target_update`, `T2_csrGraphEdit_1hop_zero_spillover`, `T2_csrGraphEdit_2hop_zero_spillover`):**
   Proves immutable COW `csrGraphEdit` preserves `ValidCSR numNodes`, shares untouched relations `r != rEdit` identically, strictly updates `(uEdit, rEdit)` and affected 2-hop paths, and leaves `csrRowSlice`, `csrMatVec`, `csrGatherVec`, `csrCompose2Hop`, and any downstream `HBRI` + frozen-MLP readout **bit-exact invariant (`0` spillover)** on EVERY 1-hop query `(u', r') != (uEdit, rEdit)` and EVERY 2-hop query avoiding `(uEdit, rEdit)`.
3. **Dense Rank-1 / Ridge Spillover Obstruction & Sphere `V24` Witness (`T2_dense_min_norm_exact_target`, `T2_dense_rank1_ridge_spillover_obstruction`, `T2_dense_basis_inevitable_spillover`, `T2_csr_0_of_21_vs_dense_spillover_witness`):**
   Proves parametrically over arbitrary dimensions `(m, dVal)` and `lambda >= 0` that `||(B + DeltaB) phi_u - B phi_u||_2^2 = ((phi_e . phi_u) / (||phi_e||^2 + lambda))^2 ||delta||_2^2 > 0` whenever `||delta||_2^2 > 0` and `phi_e . phi_u != 0`, proves spanning-key zero-collateral impossibility, and certifies on the 24-entity sphere `V24` (`x^2 + y^2 + z^2 = 49`) `0/21` CSR spillover vs `19/21` linear and `21/21` positive-cone quadratic gated-MLP dense spillover.

### Theorem Family 3 — `BottleneckHolonomyObstruction` (`28 / 28` Literal `[]` Axioms)
1. **Parametric Hub Cycle Zero-Holonomy Recovery (`T3_roundtrip_subspace_zero_holonomy`, `T3_cycle_ABA_faithful_zero_holonomy`, `T3_arbitrary_cycle_zero_holonomy`):**
   Proves by induction over arbitrary finite-length hub cycles `A -> m_1 -> ... -> m_k -> A` that whenever intermediate hub bottlenecks preserve hub coordinates (`T_{H<-M} T_{M<-H} = id` on hub states and `T_{A<-H} T_{H<-A} = id` on `S_A`), closed-loop holonomy vanishes identically (`holonomySq = 0`), even when `d_B < d_A` and `T_{B<-H} T_{H<-B} != I_{d_B}` on ambient `B`.
2. **General Constructive Rank-Deficiency / Bottleneck Obstruction (`T3_exists_nonzero_int_kernel`, `T3_exists_nonzero_rat_kernel`, `T3_bottleneck_rank_deficiency_obstruction`, `T3_embedded_subspace_cycle_bottleneck_obstruction`):**
   Constructive fraction-free Gaussian elimination (`findIntKernel` / `findRatKernel`, pure structural recursion on `m`) proving for **ALL `d_hub < d_true`** and **EVERY** `T_hb` (`d_hub x d_true`), `T_bh` (`d_true x d_hub`) the existence of a computable nonzero factual vector `v in ker(T_hb)` (`||v||_2^2 > 0`) with `holonomySq (T_bh o T_hb) v = ||v||_2^2 > 0`, plus general embedded-subspace closed-cycle obstruction.
3. **Constructive `6 -> 4 -> 6` Rectangular Bottleneck & 3-Plane Grassmannian Loop Witnesses (`T3_bottleneck_6_4_6_witness`, `T3_grassmannian_3plane_loop_witness`):**
   Certifies non-diagonal `SO(6)/SO(4)/SO(6)` `6 -> 4 -> 6` bottleneck `||T_{B<-H} T_{H<-B} - I_4||_F^2 = 2`, unseen `test_2d` error `0` (`r_hub = 2 = r_true`), rank-deficient (`r_hub = 2 < r_true = 3`) operator defect `1` & held-out error `54`, and 3-plane `A -> B -> C -> A` Grassmannian loop holonomy `8/325 > 0` (projector loop `1081517/3570125 > 0`).

---

## 2. Deterministic Verification Matrix (`$0.00` CPU)

| Gate | Command / Scope | Observed Outcome |
|---|---|---|
| **`3x` Clean `lake build` Determinism** | `lake clean && lake build` (`3x`) | **Bit-Exact PASS (`3/3`, `RC=0`, `0` warnings):** `HBRIIntertwiner.olean` `sha256:9738cc0c768e299cb3d86f4c908befaba40f9cc8928dcdda21b2d980ec20ce79`, `VerifyAxioms.olean` `sha256:7d6857eb1b372f73f726c95fad96ba19a2bd66eea913dbda2fadb7ab4caaa73b` |
| **Unified `#print axioms` (`VerifyAxioms.lean`)** | `lake env lean VerifyAxioms.lean` | **PASS (`299 / 299` literal `[]`):** `299` lines, `299` `does not depend on any axioms` |
| **Live External Kernel Replay (`leanchecker`)** | `lake env leanchecker --fresh HBRIIntertwiner` & `lake env leanchecker --fresh VerifyAxioms` | **PASS (`RC=0` on both modules)** |
| **Static Lean 4 & Safety Audit (`audit-check`)** | `python3 -B -m aletheia audit-check <PATH> --safety-scan [--lean-audit]` on `HBRIIntertwiner.lean` (`--lean-audit`), all `5` package files, `scratch/hbri_lean4/`, and this receipt | **PASS (`0` Lean findings, `0` notices, `0` safety findings, `0` leaks, `0` CRLF, `0` symlinks)** |

---

## 3. Pinned Staged Package Digests (SHA-256)

| File (Relative Path) | Lines | SHA-256 |
|---|---:|---|
| `scratch/hbri_lean4/lean-toolchain` | `1` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `scratch/hbri_lean4/lakefile.toml` | `9` | `ff609ea167930901ecad3a5a1be4de6a1d394618c58d00ee56a92ef15427246c` |
| `scratch/hbri_lean4/lake-manifest.json` | `6` | `45adf13f8bfa1bcc89fc0799ec6705eb70dff89420362a6c6f45cb7a3879c80f` |
| `scratch/hbri_lean4/HBRIIntertwiner.lean` | `4,779` | `b9a2db501916963eed72df8d71b81637886874b3d443d711d773fed54ca462cb` |
| `scratch/hbri_lean4/VerifyAxioms.lean` | `308` | `2efa79292ec75337ea444df0d0ae68b0778650fd9fcce3a055140c861671d19a` |
