[← Back to Repository Overview](../README.md) · Previous: [← Paper II](../02_quaternionic_dirac/) · Next: [Paper IV — Planck to Hubble →](../04_planck_to_hubble/)

# Paper III: Dynamical Field Equations from Vacuum Bandwidth

### *Derivation of the dynamical field equations from the vacuum information bandwidth limit*

| Dimension | Scope |
| :--- | :--- |
| **Editions** | Full Reference (73 pp.) · Medium Journal Edition (18 pp.) · 4-Page PRL Summary |
| **Python Verification** | **[`verification/dynamical_fields_check.py`](verification/dynamical_fields_check.py)** — **`751 / 751`** passing SymPy/NumPy checks across all 118 numbered equations with negative-control mutants ([reproduction guide](verification/README.md)) |
| **Lean 4 Formalization** | **[`lean/`](lean/)** (`DynamicalFields`: 3 modules, **89** public theorems) + shared **[`../common/lean/`](../common/lean/)** (`PhysicsCommon`) — sorry-free, standard axioms only |
| **Bibliography** | [`references-dynamical-fields.bib`](references-dynamical-fields.bib) (self-contained, 185 verified citations) |

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (73 pp.)</th>
      <th width="33%" align="center">Medium Paper (18 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="dynamical_fields_full.pdf"><img src="dynamical_fields_full_thumb.png" alt="Derivation of the Dynamical Field Equations Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="dynamical_fields_medium.pdf"><img src="dynamical_fields_medium_thumb.png" alt="Derivation of the Dynamical Field Equations Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="dynamical_fields_short.pdf"><img src="dynamical_fields_short_thumb.png" alt="Derivation of the Dynamical Field Equations Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="dynamical_fields_full.pdf"><strong>PDF</strong></a> · <a href="dynamical_fields_full.tex">LaTeX</a><br><code>dynamical_fields_full.pdf</code></td>
      <td width="33%" align="center"><a href="dynamical_fields_medium.pdf"><strong>PDF</strong></a> · <a href="dynamical_fields_medium.tex">LaTeX</a><br><code>dynamical_fields_medium.pdf</code></td>
      <td width="33%" align="center"><a href="dynamical_fields_short.pdf"><strong>PDF</strong></a> · <a href="dynamical_fields_short.tex">LaTeX</a><br><code>dynamical_fields_short.pdf</code></td>
    </tr>
  </tbody>
</table>

---

## Overview

[Papers I](../01_spectral_gradient_mechanics/) and [II](../02_quaternionic_dirac/) derived particle motion on prescribed gravitational and electromagnetic fields. **Paper III** closes the reverse arrow—how matter generates those fields—by showing that three Planck-scale vacuum information-bandwidth axioms uniquely imply the full nonlinear Einstein equations, while a parity-even biquaternionic field action yields coupled Maxwell–Dirac electrodynamics.

The derivation resolves the apparent circularity of saying "time dilation causes gravity" into a non-circular two-scale hierarchy separating the Planck scale ($`\ell_P`$) from the Compton matter scale ($`\bar{\lambda}_C`$), recovers exact general-relativistic optics without double-counting curvature, and classifies propagating gravitational waves into an exhaustive trichotomy backed by six low-energy falsifiers.

---

## Significant Findings

- **Why spin-2 gravity is unavoidable:** Matter kinematics alone cannot determine field sources or coupling constants, and any pure scalar-lapse theory of gravity fails five independent relativistic tests—light deflection and Shapiro delay, geodetic spin precession, Mercury's perihelion advance, frame dragging, and gravitational radiation—forcing dynamical spin-2 geometry.
- **Coupled single-biquaternion Maxwell–Dirac electrodynamics:** Adjoining the unique lowest-order parity-even biquaternionic field action to an automatically self-adjoint quaternionic Dirac Lagrangian yields the coupled Maxwell–Dirac equations, exact Poynting–Lorentz balance, unitary curved-space optical evolution, and a direct extension to $`\mathrm{SU}(3)_c`$ color fields.
- **Nonlinear Einstein gravity from vacuum bandwidth:** Three local axioms—universal horizon capacity $`\eta = 1/(4\ell_P^2)`$, lossless local null-horizon information balance, and covariant stress-energy conservation—uniquely yield the full nonlinear Einstein equations $`G_{\mu\nu} + \Lambda g_{\mu\nu} = (8\pi G/c^4)T_{\mu\nu}`$ without postulating an Einstein–Hilbert action. Mass loads local Planck-scale vacuum bandwidth and slows clocks to maintain balance, cleanly separating ultraviolet horizon physics ($`\ell_P`$) from macroscopic matter probes ($`\bar{\lambda}_C`$).
- **Bulk vacuum energy decouples while Casimir cavities gravitate:** Uniform Lorentz-invariant quantum vacuum energy contributes zero flux across null horizons and zero linear coupling to gravitational waves, removing the naive $`10^{120}`$ shift and leaving $`\Lambda`$ as a cosmological boundary constant (while noting that phase-transition changes in vacuum energy remain open). By contrast, boundary-confined Casimir cavities produce nonzero anisotropic null flux, exact isotropic gravitational weight $`E_\text{Cas}/c^2`$, and direct gravitational-wave coupling.
- **Exact flat-coordinate optics and exclusion of double counting:** Curved-space electrodynamics is algebraically equivalent to flat-space optics with matched permittivity and permeability, enforcing zero classical gravitational birefringence. Solving curved atoms shows that atomic Bohr radii contract spatially as $`a_B/W`$, doubling Einstein's 1911 deflection ($`0.875''`$) to the full 1915 value ($`1.75''`$) and reducing all Schwarzschild geodesics to flat-space refraction. Adding curved space *on top of* flat-coordinate refraction double-counts gravity by $`+50\text{--}72\%`$ on orbits and quadruples gravitational-wave power, while rival scalar and exponential optical models diverge observably in 2PN bending and black-hole shadows.
- **Proper Planck-aperture invariance and minimal kugelblitz floor:** Local Position Invariance forbids horizon-scale shrinkage of the proper Planck length ($`\ell_{P,\text{prop}} \equiv \ell_P`$) while keeping horizon pixel counts exact. Requiring invariant mass to exceed Compton localization establishes a minimal Schwarzschild black-hole floor at $`M_{\min} = m_P/\sqrt{2}`$ and $`R_{s,\min} = \sqrt{2}\,\ell_P`$, closing sub-Planckian collapse below the QED Schwinger regime.
- **Self-dual spin unification and one-loop spectral induction:** A self-dual biquaternionic formulation unifies massless spin-$`\tfrac{1}{2}`$, spin-1, and spin-2 fields under one first-order wave operator and generates algebraic Einstein–Cartan axial torsion for fermions, while one-loop Dirac spectral induction simultaneously induces Einstein–Hilbert gravity and QED running (with Standard Model Higgs-coupling sign sensitivity, regulator-dependent gauge terms, and ultraviolet ghost scales audited explicitly).
- **Exhaustive radiative gravitational-wave trichotomy and open UV inputs:** Causality and Bell no-signaling deductively exclude deterministic mean-field gravitational waves, leaving exactly two viable radiative branches: (I) constrained non-radiative potentials paired with quantized spin-2 effective-field-theory gravitons (generating coherent BMV entanglement), or (II) linear stochastic classical–quantum gravity with zero BMV entanglement and a mandatory diffusion–decoherence trade-off already squeezed 15–25 orders of magnitude. The empirical value of $`\ell_P`$, the numerical value of $`\Lambda`$, ultraviolet horizon microstate counting, and the experimental choice between Branches I and II remain open.

---

## Resolved long-standing questions

Because Axioms B1–B3 recover **exact** 4D Einstein gravity, the unconditional core forbids classical low-energy anomalies (MOND, Lorentz-violating dispersion, scalar gravitational waves) while resolving six foundational paradoxes:

- **Why pure scalar gravity fails and dynamical spin-2 geometry is unavoidable** *(Unconditional; Lean 4 verified algebraic/PPN/4D pigeonhole core in `ScalarNoGoAndLovelock.lean`, with full manifold classification citing Lovelock 1972)*: Matter kinematics alone cannot determine field sources, and pure scalar-lapse gravity fails five independent relativistic tests (light bending and Shapiro delay, geodetic precession, Mercury's perihelion, frame dragging, and gravitational radiation).
- **"Time dilation causes gravity" circularity** *(Unconditional under B1–B3; Lean 4 verified null-cone uniqueness, Bianchi closure, and two-scale hierarchy in `BandwidthGravity.lean` & `ScalarNoGoAndLovelock.lean`)*: Resolved into an acyclic two-scale hierarchy ($`\ell_P \ll \bar{\lambda}_C`$) in which Planck-scale horizon-capacity balance fixes the nonlinear metric $`g_{\mu\nu}`$, which then steers macroscopic Compton-scale matter through smooth clock-rate gradients $`\nabla\alpha`$.
- **Bulk quantum vacuum energy ($`10^{120}`$) vs. gravitating Casimir cavities** *(Unconditional under B1–B3; Lean 4 verified algebraic null-flux and TT-coupling identities in `BandwidthGravity.lean`)*: Uniform Lorentz-invariant vacuum stress contributes zero null-horizon flux and zero linear coupling to gravitational waves—demoting $`\Lambda`$ to a cosmological boundary constant without fine-tuning—whereas boundary-confined Casimir cavities produce nonzero anisotropic null flux, exact isotropic passive weight $`E_\text{Cas}/c^2`$, and direct gravitational-wave coupling (phase-transition vacuum shifts and the numerical value of $`\Lambda`$ remain open).
- **Einstein's 1911–1915 factor of two & spatial-curvature / gravitational-wave double counting** *(Unconditional; Lean 4 verified constitutive dispersion, ruler scaling, and double-counting identities in `BandwidthGravity.lean`)*: Exact Tamm–Plebański constitutive duality proves zero classical gravitational birefringence and atomic Bohr-ruler contraction ($`a_{B,\text{coord}} = a_B/W`$), doubling $`0.875''`$ to $`1.75''`$ while proving that adding curved geometry on top of flat-coordinate refraction overshoots orbits by $`+50\text{--}72\%`$ and quadruples gravitational-wave power.
- **Sub-Planckian kugelblitz paradox** *(Unconditional under B1–B3; Lean 4 verified algebraic floor in `BandwidthGravity.lean`)*: Proper Planck-aperture Local Position Invariance ($`W_{\text{Planck,prop}} \equiv 1`$) combined with center-of-momentum Compton localization imposes an observer-independent minimal Schwarzschild floor ($`M_{\min} = m_P/\sqrt{2}`$, $`R_{s,\min} = \sqrt{2}\,\ell_P`$), closing sub-Planckian collapse below QED's Schwinger regime.
- **Belenchia–Wald radiative causality-complementarity paradox & graviton trichotomy** *(Unconditional; Lean 4 verified algebraic complementarity and finite-dimensional LOCC/PPT separability bounds in `SelfDualAndRadiative.lean`)*: Quantifies why spacelike tidal sensing requires graviton emission that decoheres the source superposition, deductively excludes deterministic mean-field gravitational waves without relying on Eppley–Hannah, and isolates the exact experimental boundary between quantized spin-2 EFT gravitons and stochastic classical–quantum gravity.

---

## Falsifiable hypotheses and proposed lab tests

| Experimental Test | Present Prediction | Falsifying Outcome | Distinguished Rival |
| :--- | :--- | :--- | :--- |
| **1. BMV + CQ trade-off** (Thm. 15) | Branch I: coherent BMV purity $`\mathrm{tr}(\hat{\rho}_1^2) = 1 - \tfrac{1}{2}\sin^2(\Delta\theta_\text{grav}/2)`$, $`D_\text{diff} \approx 0`$; Branch II: $`0`$ entanglement, $`4 D_\text{diff} D_\text{dec} \ge \hbar^2`$ | Calibrated coherent BMV null refutes $`H_\text{grav,pair}`$; matched-pair $`4 D_\text{diff}^\text{upper} D_\text{dec}^\text{upper} < \hbar^2`$ or BMV $`> 0`$ refutes Branch II | Separates Branch I emergent TT EFT from Branch II stochastic CQ gravity (squeezed 15–25 orders) |
| **2. Geometric-optics birefringence** (Thm. 6) | Exact $`\varepsilon^{ij}/\varepsilon_0 \equiv \mu^{ij}/\mu_0 \implies \Delta c_\text{pol}/c = 0`$ at $`O(\lambda^0)`$ eikonal (post-eikonal spin-Hall & QED $`a_6`$ intact) | Confirmed classical $`O(\lambda^0)`$ non-magnetic gravitational polarization splitting (pulsars, EHT) | QED magnetic birefringence & dispersive LIV/QG birefringence |
| **3. 2PN / shadow / EMRI** (Prop. 3) | $`b_\text{crit} = 3\sqrt{3}\,r_g \approx 5.196\,r_g`$, $`\Delta\phi_\text{2PN} = \tfrac{15\pi}{4}(r_g/b_\text{imp})^2`$, $`r_\text{ISCO} = 6r_g`$, horizon $`u(R_s) = 1`$ | Shadow excess $`\gtrsim 4.6\%`$ (ngEHT/BHEX $`\sim 1\%`$) or LISA EMRI ISCO inconsistent with fitted Kerr parameters | Puthoff PV ($`2e\,r_g`$, $`4\pi`$, $`6.338\,r_g`$, wormhole) & scalar $`\mathsf{K} = \alpha^{-2}`$ ($`5.545\,r_g`$) |
| **4. Casimir vs. bulk vacuum & GW reciprocity** (Cor. 4) | Uniform $`T^\text{vac}_{kk} \equiv 0`$ & $`T^\text{vac}_{\mu\nu}h^{\mu\nu,\text{TT}} \equiv 0`$; Casimir $`4\rho_\text{Cas}\cos^2\theta`$ null flux, $`1\times E_\text{Cas}/c^2`$ isotropic WEP weight, $`+2\rho_\text{Cas} h_+`$ TT (rigid $`-2h_+`$, free $`-\tfrac{5}{2}h_+`$) | Zero or anisotropic gravitational weight of a self-supporting Casimir cavity in an Archimedes-class balance | Naive action-coupled $`\Delta\Lambda = \tfrac{8\pi G}{c^4}\rho_\text{vac}`$ vs. null-horizon decoupling |
| **5. Spin-2 GW polarizations** (Thm. 10) | Pure $`+/\times`$ TT modes; strictly zero scalar breathing ($`h_b = 0`$) or longitudinal GW polarizations | Confirmed spin-0 or longitudinal GW polarization (LVK, Einstein Telescope, PTAs) | Scalar-tensor & flat/conformal scalar-bandwidth gravity models |
| **6. Nuclear vs. optical clocks** (Thms. 5, 7) | Universal $`E_{n,\text{coord}} = \alpha E_{n,\text{prop}} \implies \Delta(\delta\nu/\nu) = 0`$ at $`10^{-19}`$ ($`^{229\text{m}}\text{Th}`$ vs. $`^{87}\text{Sr}`$, $`^{27}\text{Al}^+`$) | Confirmed composition-dependent gravitational redshift between QCD- and EM-dominated clocks | Dilaton or non-metric clock-coupling models |

---

## Symbolic & Numerical Verification Suite

Every one of the 118 numbered equations and bounds in [`dynamical_fields_full.tex`](dynamical_fields_full.tex) is verified in manuscript order with mandatory negative-control mutants and strict backward-DAG coverage:

| Script / Audit | Size | Checks | Coverage |
| :--- | ---: | ---: | :--- |
| [`verification/dynamical_fields_check.py`](verification/dynamical_fields_check.py) | 5,248 lines / 118 blocks | **751 / 751** | [`dynamical_fields_full.tex`](dynamical_fields_full.tex) in manuscript order: scalar no-go & Lovelock uniqueness, vacuum bandwidth Einstein derivation, vacuum decoupling & Casimir–GW reciprocity, flat-space Hessian Riemann reduction & Jacobi–Maupertuis geodesics, spatial-curvature & TT double-counting exclusion, proper Planck LPI & kugelblitz floor, self-dual unification, torsion, and radiative trichotomy. |
| [`../common/verification/dag_check.py`](../common/verification/dag_check.py) | 561 lines | `--strict` + 3 editions | Enforces strict 118-block manuscript-order alignment & acyclic backward `Derived from` DAG on `dynamical_fields_full.tex` + reference checks on `dynamical_fields_medium.tex` and `dynamical_fields_short.tex` (`0` violations). |

---

## Lean 4 Formalization (`DynamicalFields` + `PhysicsCommon`)

Paper III's formalization compiles on `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) with `0` errors, `0` `sorry`s, and `0` custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). Package [`lean/`](lean/) (`DynamicalFields`) contains **3 leaf modules** (`4,922` leaf lines, **89** public theorems), depends on shared [`../common/lean/`](../common/lean/) (`PhysicsCommon`), and is itself imported by Papers IV and V:

| Module | Lines | Proofs | Core Theorems Formalized |
| :--- | ---: | ---: | :--- |
| [`lean/DynamicalFields/ScalarNoGoAndLovelock.lean`](lean/DynamicalFields/ScalarNoGoAndLovelock.lean) | 1,001 | 28 pub | `nordstrom_scalar_gravity_obstruction`, `static_lapse_only_obstruction`, `ppn_1pn_uniqueness`, `matter_only_variation_obstruction`, `lovelock_4d_uniqueness_and_higher_vanishing` (4D 5-index pigeonhole vanishing & 1D contracted-Bianchi coefficient uniqueness; manifold classification cites Lovelock 1972), `schwarzschild_exact_nonlinear_vacuum_and_komar`, `biquat_sl2c_lorentz_invariance`, `rindler_unruh_clausius_einstein_coupling`, `null_cone_symmetric_tensor_uniqueness`, `bianchi_fixes_cosmological_constant` |
| [`lean/DynamicalFields/SelfDualAndRadiative.lean`](lean/DynamicalFields/SelfDualAndRadiative.lean) | 1,229 | 31 pub | `quaternionic_dirac_self_adjoint_and_interaction`, `simplicity_hodge_and_maxwell_unification`, `plebanski_scalar_curvature_and_holst_bianchi`, `weyl_rs_tt_wave_equation`, `euclidean_clifford_4x4_identities`, `sm_sakharov_sign_and_kabat_audit`, `einstein_cartan_axial_torsion_and_static_weyl`, `locc_preserves_separability` (with `PosSemidef`, Peres–Horodecki PPT & `bellPhiPlus_not_separable`), `radiative_trichotomy_branch0_and_branch1`, `belenchia_wald_complementarity_bound`, `postquantum_cq_diffusion_decoherence_tradeoff` |
| [`lean/DynamicalFields/BandwidthGravity.lean`](lean/DynamicalFields/BandwidthGravity.lean) | 2,692 | 30 pub | `planck_bandwidth_identities`, `bandwidth_balance_uniquely_fixes_einstein_tensor`, `plebanski_perfect_square_zero_birefringence`, `stationary_plebanski_perfect_square_zero_birefringence`, `tt_wave_fermi_sgm_and_spin2_necessity`, `spin0_breathing_wave_michelson_null`, `spatial_curvature_and_tt_double_counting_exclusion`, `vacuum_energy_null_horizon_decoupling`, `horizon_entropy_lambda_identity`, `casimir_gw_reciprocity_vs_bulk_vacuum`, `two_scale_acyclicity_theorem`, `flat_space_hessian_and_schwarzschild_harmonic`, `jacobi_maupertuis_all_orders_flat_geodesics`, `unwarped_planck_substrate_and_kugelblitz_floor` |

**Exact rational & algebraic certificates:** `DynamicalFields` certifies key obstructions and inequalities purely in Lean's kernel (`96` `norm_num`, `16` `ℚ`), including exact perfect-square dispersion certificates (`plebanski_perfect_square_zero_birefringence`, `stationary_plebanski_perfect_square_zero_birefringence`), exact rational Sakharov/Kabat species counts (`sm_sakharov_sign_and_kabat_audit`), Peres–Horodecki PPT & Bell non-separability witnesses (`locc_preserves_separability`, `bellPhiPlus_not_separable`), and exact algebraic complementarity/floor bounds (`belenchia_wald_complementarity_bound`, `unwarped_planck_substrate_and_kugelblitz_floor`).

---

## Reproducing Checks & Building from Source

For exact commands to run the 751-check Python suite, `--strict` DAG audits across all three editions, Lean 4 build & kernel axiom audit, and LaTeX PDF compilation, see **[`verification/README.md`](verification/README.md)**.
