[← Back to Repository Overview](../README.md)

# Common Verification & Lean 4 Infrastructure (`common/`)

Shared tooling, citation audits, primary-source literature archives, and foundational Lean 4 modules used by more than one paper across the six-paper series.

---

## 1. Shared Verification Assets (`common/verification/`)

| Path | Scope |
| :--- | :--- |
| [`verification/README.md`](verification/README.md) | Commands for running repository-wide DAG checks across all 18 `.tex` manuscripts and building/auditing the shared `PhysicsCommon` Lean 4 library. |
| [`verification/dag_check.py`](verification/dag_check.py) | 561-line automated backward-DAG, `\label`/`\ref`, manuscript-order equation alignment, and `--strict` coverage linter enforced across all 18 `.tex` manuscripts (`0` violations). |
| [`verification/bib.md`](verification/bib.md) | 14,338-line full-text citation verification record grounding references across Papers I–V directly against primary literature (plus 41 inherited `VERIFIED` keys cross-referenced by Paper VI's [`06_octonionic_reality/verification/bib.md`](../06_octonionic_reality/verification/bib.md)). |
| [`verification/source/`](verification/source/) | 32 archived primary-source arXiv/literature packages referenced across multiple papers. |

---

## 2. Shared Lean 4 Library (`common/lean/`, package `PhysicsCommon`)

Compiles on `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) with `0` errors, `0` `sorry`s, and `0` custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). Holds the **8 foundational Lean 4 modules** (`2,478` leaf lines, **157** public theorems) shared across multiple papers, plus the single shared Mathlib4 cache at `common/lean/.lake/packages` (reused via `packagesDir = "../../common/lean/.lake/packages"` by all six per-paper Lean packages so Mathlib is downloaded and built once).

| Module | Lines | Proofs | Shared Across | Core Theorems Formalized |
| :--- | ---: | ---: | :--- | :--- |
| [`lean/Common/Basic/Dimensions.lean`](lean/Common/Basic/Dimensions.lean) | 138 | 11 pub | Papers I, III | `no_grav_action_constant`, `dimMatrix_det` ($`\det = 2`$), `dimMatrix_mul_inv`, `planck_force_cancel_hbar`, `hbar_cancels_grav_force`, `radians_per_crossing_scale_invariant` |
| [`lean/Common/Algebra/QuaternionSpinor.lean`](lean/Common/Algebra/QuaternionSpinor.lean) | 179 | 25 pub | Papers I, II, III, V, VI | `e1_sq`..`e1_mul_e3`, `vector_quaternion_product`, `quatToSpinor_spinorToQuat`, `sigma1_eq_quat`..`neg_i_sigma3_eq_left_e3`, `spinQuat_matches_pauli`, `spinQuat_right_phase_invariant`, `spinQuat_left_rotor` |
| [`lean/Common/Algebra/BimoduleOctonions.lean`](lean/Common/Algebra/BimoduleOctonions.lean) | 482 | 79 pub | Papers II, V, VI | `quat_bimodule_commutator`, `linearMap_jacobi`, `single_elem_closure_iff_assoc`, Fano `Oct` (`normSq_mul`, `left_alternative`, `right_alternative`, `commutant_collapse`, `no_commuting_complex_structure`, `oct_element_jacobi_failure`, `oct_clifford_anticomm`, `d7_real_symbol_elliptic`), `bimoduleFlow_ode`, `bimoduleFlow_norm_blowup` |
| [`lean/Common/Algebra/WeylUniqueness.lean`](lean/Common/Algebra/WeylUniqueness.lean) | 124 | 6 pub | Papers II, V | `twoSidedOp_linearIndependent` (16-element basis), `scalar_op_uniqueness`, `majoranaConj`, `majoranaConj_sq`, `majoranaConj_anticomm_e3`, `majoranaConj_comm_left`, `majoranaConj_normSq` |
| [`lean/Common/Differential/MaxwellBiquat.lean`](lean/Common/Differential/MaxwellBiquat.lean) | 369 | 8 pub | Papers I, II | `biquat_maxwell_iff_four_equations` (all 4 Maxwell equations in `Biquat`), `biquat_dalembert_and_charge_conservation`, `div_curl_zero`, `faraday_from_potentials`, `charge_conservation_from_maxwell`, `rs_vector_energy_density`, `optical_maxwell_factorization`, `congruence_symmetric` |
| [`lean/Common/Differential/CurvedKinematics.lean`](lean/Common/Differential/CurvedKinematics.lean) | 708 | 15 pub | Papers I, II | `schwarzschild_strong_field_triad` (with `HasDerivAt`), `isotropic_schwarzschild_proper_accel` (with `HasDerivAt`), `general_static_slice_proper_accel_norm`, `equivalence_principle_freefall`, `grav_pair_counting_3`, `bmv_entanglement_purity` (direct partial trace `Tr₂(|Ψ⟩⟨Ψ|)`), `sn_two_site_orthogonalization`, `sn_two_site_ode_solution_and_orthogonalization` (full complex `HasDerivAt` nonlinear Schrödinger–Newton ODE solution + orthogonalization), `eih_sandwich_symmetric`, `eihKernel_transverse`, `radiative_meanfield_gw_power_bias`, `bekenstein_bh_saturation`, `horizon_zitter_and_tolman_gap` |
| [`lean/Common/Operators/WeightedHilbert.lean`](lean/Common/Operators/WeightedHilbert.lean) | 148 | 5 pub | Papers I, II | `weighted_norm_equiv_integral`, `lapse_rescaling_isometry`, `weighted_to_unweighted_symmetric`, `ehrenfest_commutator_derivative`, `sgm_ehrenfest_force_law` |
| [`lean/Common/Operators/CInverseSeries.lean`](lean/Common/Operators/CInverseSeries.lean) | 330 | 8 pub | Papers II, III | `riccatiQ_contraction`, `W_binomial_ball_bound`, `cauchy_truncation_remainder`, `lapse_kinetic_identity`, `dressed_square_first_order`, `lorentz_scalar_dressing_split`, `geodetic_ppn_coefficient`, `app_a6_shift_counterexample` |

All six per-paper Lean packages (`01_spectral_gradient_mechanics/lean`, `02_quaternionic_dirac/lean`, `03_dynamical_fields/lean`, `04_planck_to_hubble/lean`, `05_particle_theory/lean`, `06_octonionic_reality/lean`) depend on `PhysicsCommon` via `path = "../../common/lean"` (with Papers IV–VI also depending on Paper III's `DynamicalFields` via `path = "../../03_dynamical_fields/lean"`, and Paper VI additionally depending on Paper V's `ParticleTheory` via `path = "../../05_particle_theory/lean"`).

**Exact rational & symbolic certificates in `PhysicsCommon`:** Shared theorems are proved symbolically over `ℝ`/`ℚ` with exact rational matrix and series bounds where concrete numbers enter (e.g., `dimMatrix_det` $`\det = 2`$ and `dimMatrix_mul_inv` in `Dimensions.lean`, `W_binomial_ball_bound` and `app_a6_shift_counterexample` in `CInverseSeries.lean`, and exact Fano multiplication/elliptic symbol certificates in `BimoduleOctonions.lean`).

---

## Reproducing Shared Checks

For commands to run repository-wide DAG linting across all 18 manuscripts and build/axiom-audit `PhysicsCommon`, see **[`verification/README.md`](verification/README.md)**.
