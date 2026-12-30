# gr-qc Lean delta audit: 886c8872 (Dec 5) → c49d9242 (Dec 30)

Scope: declarations that changed between the commits, from namespace-normalised diffs, judged by reading (Lean not installed). Nothing is quoted; claims are paraphrased. Rows: `old_files_delta_audit.json` (42).

## Summary

- **No declarations were removed.** 22 were added and 20 modified. Classes: G = 7, A = 18, C = 8, T = 9.
- **Rename-only files confirmed:** GaussAndRelay, PhotonAndLocalization, and the Common Algebra/Basic/Operators files differ only in namespace and paper-path strings. SevenFrontiers and Octonionic7D also carry one small conjunct addition each (see below).
- **Small changes outside the listed substantive set:**
  - `spin8_hopf_characteristic_classes` (Octonionic7D L1734) gains a sign conjunct.
  - `quaternionic_axion_vafa_witten_minimum` (SevenFrontiers L1317) gains strict positivity.
  - Docstring-only: WeightedHilbert (bounded operators), AbstractDerivations (sign fix), FourForcesAndSM ("SGM" branding removed), ScalarNoGoAndLovelock.
- **Main trend: proofs became more genuine.** Several old "let-defined derivative" formulas now have real Mathlib `HasDerivAt` proofs:
  - CurvedKinematics: Schwarzschild lapse and isotropic log-lapse.
  - ChiralRotor: the rest-frame chiral ODE.
  - PhaseSpace: the Hessian symmetry hypothesis is now discharged by Mathlib's Schwarz theorem.
  - `bmv_entanglement_purity` now builds the reduced density matrix by explicit partial trace.
- **No statement got weaker in its conclusion.** Hypotheses were added in two places:
  - `thm_levels_crossed_one_to_one` and `MonotoneScalarMatchingData` gained continuity of the first-order action I₁, needed for the new backward direction.
  - `grav_unweighted_weyl_form_identity` gained two-sided inverse hypotheses for N and g, needed for the new reverse kernel lift.
- **Docstrings that now claim less (all are honest corrections):**
  - `unbounded_P_graph_contraction`: from "the graph map is a contraction" to a statement about a single eigenstate.
  - `lovelock_4d_uniqueness_and_higher_vanishing`: from "smooth spacetime" to "1D curve parameter". The declaration name still says "4d".
  - `conditional_em_bridge_closure`: now explicitly says it is conditional on H1a.
- **Docstring-vs-statement gaps in the new code:**
  1. `biquat_dalembert_and_charge_conservation` (MaxwellBiquat L179): part (3) is just "nonzero constant × X = 0 ⇒ X = 0"; F is never assumed to solve Maxwell, so conservation is not "forced" as claimed.
  2. `sn_two_site_ode_solution_and_orthogonalization` (CurvedKinematics L385): a "derivation" that only verifies a supplied ansatz for a two-site toy, not the Schrödinger–Newton PDE.
  3. `weyl_is_it_invariance_and_breaking_discriminants` (CosmologyAndRadiative L969): billed as an "experimental differentiation boundary"; actually degree-zero scaling identities plus one chain-rule derivative.
  4. `weyl_momentum_redshift_and_flatness` (L1013): "flatness uniqueness" is just the fact that 6k/a² = 0 exactly when k = 0.
  5. `eriksen_real_part_lower_bound` (Riccati L450): the bounds S, T ≥ 1/√2 are assumed; "skew-adjoint" in the docstring is plain adjointness in the hypothesis.
  6. `gordon_current_decomposition` (GordonAndCloud L342): real quaternion algebra, but on jets: derivatives are free variables and the curl/time-derivative terms are product-rule stand-ins.
  7. MaxwellBiquat L60–93: `biqMul` is never used; the speed-of-light hypothesis of `biquat_maxwell_iff_four_equations` appears unused.
  8. `casimir_gw_reciprocity_vs_bulk_vacuum` (BandwidthGravity L1378): the new Laue cancellation follows directly from hypothesised virial equations.
  9. `spatial_curvature_and_tt_double_counting_exclusion` (L2493): additions are linear-function evaluations and a linearity fact; the real-exponent change is cosmetic.
- **The strongest new genuine content:**
  - `eriksen_block_decoupling` now gives explicit diagonal blocks, proved in an arbitrary star ring.
  - The two-way semiclassical level theorems, though still conditional on the assumed matching package.
  - The new `HasDerivAt` verifications listed above.
  - The trigonometric ordering added to `schwarzschild_interior_analytic_ordering_and_unsquared_root`.

## Headline table (Papers I–V)

Status codes: (i) proved; (ii) proved conditional on stated hypotheses; (iii) only the arithmetic consequence is checked; (iv) not formalized.

| Paper / headline | Where (new file, line) | What Lean actually proves (paraphrase) | Touched by delta? | Status |
|---|---|---|---|---|
| I: F = −ħ∇ω | PhaseSpace `route_I_force_frequency` L32; new `route_II_convective_cancellation_C2` L110, `legendre_bridge_hasDerivAt` L125, `spectral_third_law_hasDerivAt` L143 | If the energy gradient equals ħ times the frequency gradient, and Hamilton's equation holds, then the force is −ħ times the frequency gradient. This is substitution. New code: Hessian symmetry is now discharged from C² smoothness; there are 1D chain-rule versions of the Legendre bridge and the third law. | Yes (additions only) | (ii), trivially: the physics is in the hypotheses |
| I: m_g = m_i | ChiralRotor `composite_virial_equivalence_general` L709 (+ Coulomb/Dirac variants) | Gravitational mass is *defined* by assumed PPN scaling exponents. It then equals inertial mass plus γ(2T − nU)/c², and the virial hypothesis cancels the γ term. The docstring admits the virial relation is external. | No (same file changed elsewhere) | (iii) |
| II: quaternionic Dirac | QuaternionSpinor/WeylUniqueness (unchanged); Riccati `eriksen_block_decoupling` L285, `eriksen_real_part_lower_bound` L450; LevelTheorems L390/L570; ChiralRotor L252 | Pauli ↔ quaternion dictionary and basis uniqueness (elementary). Eriksen unitarity/decoupling with diagonal blocks in any star ring, given a Riccati solution. Two-way level matching from an assumed Olver/Sturm package. Rest-frame chiral solution checked against its ODE. | Yes | (ii) for algebra and conditional semiclassics; the PDE/spectral-theory equivalence is (iv) |
| III: √2·ℓ_P BH floor | GaussAndRelay `kugelblitz_floor_identities` L95; BandwidthGravity `unwarped_planck_substrate_and_kugelblitz_floor` L1997 | With the minimum mass *defined* as m_P/√2, the Schwarzschild radius is √2·ℓ_P, the area is 8πℓ_P², and the entropy is 2πk_B. Nothing shows that this is a floor. | No | (iii) |
| III: bandwidth axioms → Einstein eqs | BandwidthGravity `bandwidth_balance_uniquely_fixes_einstein_tensor` L558; `sgm_1pn_gravitational_closure_from_bandwidth` L687 | Genuine pointwise linear algebra: a symmetric 4×4 tensor that vanishes on all Minkowski null vectors is a multiple of η. So the assumed balance on each null vector gives R + fη ∝ T. With the contracted Bianchi identity and conservation *assumed* along a 1D path, f = −R/2 + Λ. The 1PN part evaluates PPN formulas at γ = β = 1. No manifold or curvature is constructed. | No (only Casimir/double-counting conjuncts changed) | (ii) |
| IV: H₀* = 68.7505 | none | The numeric value is absent from all Lean files: grep for 68.7, 6875, km/s and Mpc finds nothing. The new `h1_saturation_ratio_epoch_scaling` (HTherm L1373) defines H₀* symbolically from r_e and ℓ_P and proves trivial ratio identities. | Yes (symbolic only) | (iv) for the number; (iii) for the symbolic definitions |
| IV: Hypothesis H1 | HTherm `conditional_em_bridge_closure` L808 and the qci/large-numbers bridges | Under the H1 saturation equation and k³ = π/2, Λ and α_G follow as algebraic consequences. The docstring now explicitly says conditional. | Doc only, plus a new T theorem | (ii)/(iii) |
| IV: Landauer radiative caps | CosmologyAndRadiative `rad_erasure_to_ckn_three_quarters_rpow` L226, `asymptotic_reversibility_bound` L395 | Ratio of the Stefan–Boltzmann ceilings to the CKN bound is (3/4)^{1/4}, plus related bound algebra. | No | (iii) |
| IV: seven Planck-to-Hubble laws | none as a set | No declaration bundles "seven laws"; identities are scattered. New Weyl theorems are A/T. | Additions only | (iv) as a unit |
| V: N_g = 3 | SevenFrontiers `three_generation_bracket` / `_iff` ~L1271–1300 | Genuine algebra: the Jordan identity holds for HermOct 3 and fails constructively for every n ≥ 4. Combined with the CP-phase count being positive exactly when n ≥ 3, n = 3 is the unique solution. The identification of generations with this matrix size, and the need for CP violation, are premises. | No (rename only) | (ii) |
| V: ℍ₀ ⊂ 𝕆 | Octonionic7D (transverse associator, g₂ stabiliser of ℍ₀) | Polynomial identities for the quaternion subalgebra and its complement in the Fano octonions; physical role not formalized. | Only the spin8 Euler sign conjunct | (i) as algebra; physical claim (iv) |
| V: Gordon decomposition (new) | GordonAndCloud L342 | Exact jet-level current split under pointwise Weyl equations (see gap 6). | Yes | (ii) at jet level |

**Bottom line:** the delta adds real calculus/algebra proofs and three honest docstring retreats, but moves no Paper I–V headline to proved. H₀* = 68.7505 and the "seven laws" remain unformalized.
