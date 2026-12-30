[← Back to Repository Overview](../README.md) · Previous: [← Paper III](../03_dynamical_fields/) · Next: [Paper V — Particle Theory →](../05_particle_theory/)

# Paper IV: Planck to Hubble

### *Planck to Hubble: holographic horizons, Gauss's law, and the radiative boundary*

| Dimension | Scope |
| :--- | :--- |
| **Editions** | Full Reference (61 pp.) · Medium Journal Edition (19 pp.) · 4-Page PRL Summary |
| **Python Verification** | **[`verification/planck_to_hubble_check.py`](verification/planck_to_hubble_check.py)** — **`659 / 659`** passing symbolic/numeric checks across all 69 displays with negative-control mutants & empirical dataset reanalyses ([reproduction guide](verification/README.md)) |
| **Lean 4 Formalization** | **[`lean/`](lean/)** (`PlanckToHubble`: 3 modules, **62** public theorems) + shared **[`../common/lean/`](../common/lean/)** & **[`../03_dynamical_fields/lean/`](../03_dynamical_fields/lean/)** — sorry-free, standard axioms only |
| **Bibliography** | [`references-planck-to-hubble.bib`](references-planck-to-hubble.bib) (self-contained, 135 verified citations) |

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (61 pp.)</th>
      <th width="33%" align="center">Medium Paper (19 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="planck_to_hubble_full.pdf"><img src="planck_to_hubble_full_thumb.png" alt="Planck to Hubble Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="planck_to_hubble_medium.pdf"><img src="planck_to_hubble_medium_thumb.png" alt="Planck to Hubble Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="planck_to_hubble_short.pdf"><img src="planck_to_hubble_short_thumb.png" alt="Planck to Hubble Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="planck_to_hubble_full.pdf"><strong>PDF</strong></a> · <a href="planck_to_hubble_full.tex">LaTeX</a><br><code>planck_to_hubble_full.pdf</code></td>
      <td width="33%" align="center"><a href="planck_to_hubble_medium.pdf"><strong>PDF</strong></a> · <a href="planck_to_hubble_medium.tex">LaTeX</a><br><code>planck_to_hubble_medium.pdf</code></td>
      <td width="33%" align="center"><a href="planck_to_hubble_short.pdf"><strong>PDF</strong></a> · <a href="planck_to_hubble_short.tex">LaTeX</a><br><code>planck_to_hubble_short.pdf</code></td>
    </tr>
  </tbody>
</table>

---

## Overview

**Paper IV** connects the smallest possible Planck-scale black hole ($`R_{s,\min} = \sqrt{2}\,\ell_P`$) to the cosmological Hubble horizon $`61`$ orders of magnitude larger, and establishes the thermodynamic ceilings governing how rapidly any physical region can process or erase information.

Throughout, the paper enforces a strict boundary between **unconditional theorems**—covering holographic Gauss's law, thermodynamic Einstein gravity, flat-space temporal-acceleration cosmology, and radiative limits on computation—and a **separate conditional hypothesis (Hypothesis H1)** linking the classical electron radius to the Hubble scale. Falsifying H1 leaves every unconditional result completely intact.

---

## Significant Findings

- **Holographic Gauss's law and discrete horizon-relay uniqueness (Unconditional):** Classical Gauss's law, Komar gravitational flux, and Bekenstein-to-black-hole entropy saturation lock together without quantized gravitons, while remaining cleanly separated from open ultraviolet microstate counting. Requiring flux conservation across discrete concentric horizon cells uniquely selects exact Schwarzschild gravity ($`\beta_\text{PPN} = 1`$), fixes the invariant cell area at $`4\ell_P^2`$, and places saturation at the $`2\ell_P`$ stretched horizon. Same-chart Heisenberg uncertainty relations remain unredshifted; gravitational redshift enters only in mixed-frame pairings.
- **Thermodynamic Einstein gravity without shear-free assumptions (Unconditional):** Closing Jacobson's 1995 derivation via finite-patch horizon bounds and fixed-volume causal-diamond equilibrium recovers the Einstein equations $`G_{\mu\nu} + \Lambda g_{\mu\nu} = (8\pi G/c^4)T_{\mu\nu}`$ without assuming shear-free null congruences.
- **Seven parameter-free Planck-to-Hubble laws and collider consistency (Unconditional):** Linking the minimal Planck cell to the Hubble sphere yields seven exact identities at strictly constant $`G`$ ($`\dot{G} = 0`$), including cosmic horizon power $`P_H = L_P/2`$, epoch-independent cosmic potential $`\chi_\text{cosmo} = 3/4`$, and scale-invariant horizon refresh rates. Reconciling global holographic cutoffs with local physics shows that cosmic entropy bounds cap uniform cosmic-volume excitations without obstructing $`14\,\mathrm{TeV}`$ collider collisions.
- **Flat-space temporal-acceleration cosmology vs. spatial expansion (Unconditional):** Uniformly accelerating proper clock rates on static flat Euclidean space ($`I_T`$) reproduce every kinematic observable of spatially flat FLRW expansion ($`I_S`$) to all orders in redshift—including Etherington distance duality, time dilation of supernovae, and isentropic CMB redshifting—while keeping coordinate volume static, conserving coordinate photon energy, and remapping the Big Bang to a regular clock-rate zero. Homogeneous $`I_T`$ strictly requires flat space ($`\Omega_k = 0`$), so a confirmed detection of spatial curvature would falsify homogeneous $`I_T`$ while leaving spatial expansion intact.
- **Radiative ceilings force asymptotic logical reversibility (Unconditional):** Closed unitary evolution incurs zero Landauer heat, whereas irreversible bit erasure must radiate heat subject to Stefan–Boltzmann surface ceilings and general-relativistic gravitational back-pressure. Consequently, any sufficiently large, high-rate physical computer must become asymptotically logically reversible. Separately, reproducing Bell–CHSH and BMV gravitational entanglement requires multi-particle states on a shared configuration space rather than separable 3D fields.
- **Conditional holographic bridge — Hypothesis H1 (Explicitly fenced):** Independently of the unconditional theorems above, postulating that real-space electron Thomson cells saturate Hubble-horizon entropy yields the zero-free-parameter bridge $`r_e^3 = \frac{2}{\pi}\ell_P^2 R_H^*`$, predicting $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$, an equivalent geometric expression for the fine-structure constant $`\alpha_\text{fs}`$, and the $`10^{40}/10^{80}/10^{122}`$ cosmic large-number ladder. An explicit audit documents its sensitivity to counting conventions and notes that reconciling present-epoch saturation with past cosmological expansion ($`z > 0`$) remains open.

---

## Resolved long-standing questions

- **Jacobson (1995) shear-free loophole in thermodynamic gravity** *(Unconditional; Lean 4 verified constant-Ricci benchmark ODE, Fubini-area/Clausius mismatch, and fixed-volume $`S^3`$ MVEH quadruple cancellation in `HorizonThermodynamics.lean`, with full RNC minimal-shear graph existence proved in Sec. 2.1 / Appendix A)*: Closes the null Codazzi obstruction forbidding identically shear-free curved patches via finite-patch Raychaudhuri remainder bounds and fixed-volume causal-diamond equilibrium, recovering Einstein's equations without assuming shear-free null congruences.
- **Origin of Gauss's law, the inverse-square law, $`\beta_\text{PPN} = 1`$, and mixed-frame uncertainty redshift** *(Unconditional on static spheres; Lean 4 verified in `GaussAndRelay.lean`)*: Flux conservation across discrete concentric horizon cells uniquely selects exact Schwarzschild gravity ($`\beta_\text{PPN} = 1`$), fixes cell area $`4\ell_P^2`$ and the $`2\ell_P`$ stretched horizon, and proves that same-chart Heisenberg bounds remain unredshifted while gravitational redshift enters strictly in mixed-frame pairings.
- **CKN cosmic holographic cutoff vs. $`14\,\mathrm{TeV}`$ LHC colliders** *(Unconditional; Lean 4 verified in `HorizonThermodynamics.lean`)*: Multi-scale Hölder subadditivity reconciles global cosmic entropy bounds ($`\sim 2.5\,\mathrm{meV}`$) with collider scattering, allowing local cutoffs up to $`1.55\times 10^9\,\mathrm{GeV} \gg 14\,\mathrm{TeV}`$ at femtometer scales while globally saturating below Hubble entropy ceilings.
- **Factor-of-2 cosmic bit-energy paradox & Dirac–Sciama constant-$`G`$ puzzle** *(Unconditional; Lean 4 verified in `HorizonThermodynamics.lean`)*: Reconciles marginal ($`\tfrac{1}{2}k_B T_\text{GH}\ln 2`$), average ($`k_B T_\text{GH}\ln 2`$), and equipartition ($`2E_H`$) horizon bit energies, and realizes Sciama's $`O(1)`$ cosmic gravitational potential ($`\chi_\text{cosmo} = 3/4`$) with strictly constant $`G`$ ($`\dot{G} = 0`$).
- **Global unitarity vs. redshift Landauer entropy paradox & physical limits on irreversible computing** *(Unconditional; Lean 4 verified algebraic/ODE core in `CosmologyAndRadiative.lean`, with COBE/FIRAS empirical bounds in `planck_to_hubble_check.py`)*: Proves cosmological redshift is strictly isentropic ($`\dot{S}_{\gamma,\text{redshift}} \equiv 0`$) and cannot cancel bulk erasure heat (with COBE/FIRAS excluding direct in-band bulk heating by $`253\text{--}527\times`$), while Stefan–Boltzmann export ceilings and GR back-pressure force large, fast physical computers toward asymptotic logical reversibility.
- **Big-Bang singularity, growing dark-energy volume, and $`I_T`$ vs. $`I_S`$ equivalence** *(Unconditional on flat $`k = 0`$ histories; Lean 4 verified kinematic/Weyl identities in `CosmologyAndRadiative.lean`)*: On spatially flat backgrounds, accelerating proper clocks ($`I_T`$) match every kinematic observable of spatial expansion ($`I_S`$) while keeping coordinate volume static, conserving coordinate photon energy, and remapping $`a \to 0`$ to a regular clock-rate zero—with confirmed spatial curvature ($`\Omega_k \neq 0`$) separating the two asymmetrically.

### Exploratory Conditional Hypothesis (Not Resolved)

- **Hypothesis H1 — Fine-structure constant ($`\alpha_\text{fs}`$), Hubble scale ($`H_0^*`$), and Weyl–Eddington–Dirac $`10^{40}/10^{80}/10^{122}`$ ratios** *(Exploratory conditional postulate — **not** an unconditional resolution; algebraic equivalences Lean 4 verified in `HorizonThermodynamics.lean`)*: Under the separate unproved postulate that real-space electron Thomson cells saturate Hubble-horizon entropy ($`r_e^3 = \frac{2}{\pi}\ell_P^2 R_H^*`$), $`\alpha_\text{fs}`$ can be rewritten geometrically as a $`2:1`$ weighted geometric mean of Planck-to-electron and Hubble-to-electron length ratios, algebraically equivalent to $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$ and organizing the $`10^{40}/10^{80}/10^{122}`$ ratios onto half-integer powers of one holographic number $`N_\text{holo}`$. **Post-hoc look-elsewhere, RG-scale, & epoch caveats:** until the ball-in-ball geometric prefactor $`k^3 = \pi/2`$, the choice of $`r_e`$ at static zero-momentum $`\alpha_\text{fs}^{-1}(0) = 137.036`$ (vs. $`\lambdabar_{C,e}`$ [$`2.57\times 10^6\times`$ lower], $`m_\mu`$ [$`8.84\times 10^6\times`$ higher], or running $`\hat{\alpha}^{(5)}(M_Z)^{-1} = 127.930`$ [$`-18.64\%`$]), and a dynamical horizon-attractor law ($`H_\infty \to H_0^*`$) are derived microscopically, matching $`H(z = 0)`$ carries a severe post-hoc convention look-elsewhere penalty across the $`248\times`$ convention table ($`4.86\text{--}1206.29\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$) and an open Copernican epoch tension against $`\Lambda\mathrm{CDM}`$'s de Sitter asymptote ($`H_\infty \approx 55.74\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$, $`> 20\%`$ below $`H_0^*`$). Falsifying H1 leaves every unconditional theorem above completely intact.

---

## Falsifiable hypotheses and proposed lab tests

| Test | Present Prediction | Falsifying Observation | Scope |
| :--- | :--- | :--- | :--- |
| **1. $`\beta_\text{PPN}`$ & constant $`G`$** | Discrete cell-relay selects $`\beta_\text{PPN} = 1`$ (all 3 rivals excluded $`> 3\times 10^3\times`$); $`\chi_\text{cosmo} = 3/4`$ at $`\dot{G} = 0`$ | Ranging excludes $`\beta_\text{PPN} = 1`$ or detects Dirac-scale $`|\dot{G}/G| \sim H_0`$ | **Unconditional** (Thms. 2, 5) |
| **2. Secular clock universality** | $`\dot{\alpha}_\text{fs}/\alpha_\text{fs} = 0`$, $`\partial_t(m_e/m_p) = 0`$ across EM, nuclear, and gravitational clocks | Confirmed secular $`^{229\text{m}}\text{Th}/^{87}\text{Sr}`$ or $`^{27}\text{Al}^+`$ drift ($`< 10^{-19}\,\mathrm{yr}^{-1}`$) | **Unconditional** (Thm. 7) |
| **3. Distance duality, GW propagation ($`\Xi_0 = 1`$), & $`I_S/I_T`$** | Exact Etherington $`D_L = (1+z)^2 D_A`$; shared GW/EM rays ($`D_L^\text{GW} = D_L^\text{EM}`$, $`\Xi_0 = 1`$, GWTC-5.0 $`1.0^{+0.3}_{-0.2}`$); homogeneous $`I_T \implies \Omega_k \equiv 0`$ (Weyl-equivalent to $`I_S`$ on $`k = 0`$) | Opacity-corrected duality, GW-speed, or $`\Xi_0 \neq 1`$ violation; $`\Omega_k \neq 0`$ asymmetrically falsifies homogeneous $`I_T`$ ($`I_S`$ survives); beyond-GR $`\ell_{P,\text{coord}}/\ell_\text{UV} \propto 1+z`$ or $`\tau'_{\min} > 0`$ | **Unconditional** (Thm. 7, Prop. 6, Rem. 5) |
| **4. CMB spectral distortions** | Strictly isentropic redshift ($`\dot{S}_{\gamma,\text{redshift}} \equiv 0`$); in-band Compton-$`y`$ bound $`4|y| < 6\times 10^{-5}`$ | Post-recombination in-band $`y > 1.5\times 10^{-5}`$ from bulk erasure (PIXIE tests to $`\sim 10^{-8}`$) | Isentropy **Unconditional**; FIRAS assumes Compton-$`y`$ spectrum (Thm. 8, Prop. 6) |
| **5. Precision $`H_0`$ & $`z > 0`$ saturation** | Holographic bridge $`r_e^3 = \frac{2}{\pi}\ell_P^2 R_H^* \implies H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$; $`N_\text{EM}(z)/(S_\text{BH}(z)/k_B) = H_0^*/H(z)`$ | **Pre-committed asymmetric falsifier (Fig. 1):** **Priority 1 ($`z=0`$)** high side $`\ge 5\sigma`$ ($`\sigma_\text{tot} \le 0.80`$; $`\le 0.76`$ for 90% power) via ladder-free GW sirens/TDCOSMO/masers or end-to-end blinded network ($`N_\text{cal} \ge 40`$, SN sys $`\le 0.4`$); low side $`\ge 5\sigma`$ ($`\sigma_\text{tot} \le 0.28\text{--}0.31`$) or practical $`\ge 3\sigma`$ ($`\sigma_\text{tot} \le 0.45\text{--}0.50`$) local convergence to corr. CMB-SPA ($`67.19 \pm 0.38`$); **Priority 2 ($`z>0`$)** DESI/Euclid $`w_0 > -1, w_a < 0`$ ruling out future floor (or $`w \equiv -1`$ locking $`+20.85\%`$/$`+23.35\%`$ overshoot) | **Conditional (Hyp. H1 only)** (Prop. 3, Fig. 1, Rem. 3, Prop. 10) |
| **6. Screened BMV entanglement** | Shared-phase lift: $`S_\text{CHSH} \le 2\sqrt{2}`$, coherent purity drop $`1 - \tfrac{1}{2}\sin^2(\Delta\theta_\text{grav}/2)`$ | Calibrated coherent BMV null refutes $`H_\text{grav,pair}`$; $`S_\text{CHSH} > 2`$ excludes all Bell-local separable 3D multi-field models on $`\bigoplus \mathcal{V}_1`$ | **Unconditional** (Thm. 10) |

---

## Symbolic & Numerical Verification Suite

Every one of the 69 numbered displays, empirical dataset reanalyses, and 220-digit stretched-horizon root calculations in [`planck_to_hubble_full.tex`](planck_to_hubble_full.tex) is verified in manuscript order with mandatory negative-control mutants and strict backward-DAG coverage:

| Script / Audit | Size | Checks | Coverage |
| :--- | ---: | ---: | :--- |
| [`verification/planck_to_hubble_check.py`](verification/planck_to_hubble_check.py) | 3,232 lines / 69 blocks | **659 / 659** | [`planck_to_hubble_full.tex`](planck_to_hubble_full.tex) in manuscript order: Gauss–Komar–Bekenstein unification, cell-relay $`\beta_\text{PPN} = 1`$ & 220-digit `mpmath` stretched horizon, Fubini & MVEH closure, 7 Planck-to-Hubble identities, Hölder CKN consistency, conditional $`H_0^*`$/QCI/$`\alpha_\text{fs}`$/$`N_\text{holo}^k`$ & 2026 CMB-SPA/H0DN/GWTC-5.0/TDCOSMO/megamaser/blinded-TRGB/asymmetric-falsifier/$`z > 0`$/QED-running audit, temporal-acceleration flatness/drift/conformal Friedmann/BL/FIRAS & $`I_S/I_T`$ experimental differentiation boundary, SBNI & Reeb–Wolf erasure, GR back-pressure & Hawking ML budget, and CHSH/BMV lifting. |
| [`../common/verification/dag_check.py`](../common/verification/dag_check.py) | 561 lines | `--strict` + 3 editions | Enforces strict 69-block manuscript-order alignment & acyclic backward `Derived from` DAG on `planck_to_hubble_full.tex` + reference checks on `planck_to_hubble_medium.tex` and `planck_to_hubble_short.tex` (`0` violations). |

---

## Lean 4 Formalization (`PlanckToHubble` + `DynamicalFields` + `PhysicsCommon`)

Paper IV's formalization compiles on `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) with `0` errors, `0` `sorry`s, and `0` custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). Package [`lean/`](lean/) (`PlanckToHubble`) contains **3 leaf modules** (`3,382` leaf lines, **62** public theorems) and depends on [`../common/lean/`](../common/lean/) (`PhysicsCommon`) and Paper III's [`../03_dynamical_fields/lean/`](../03_dynamical_fields/lean/) (`DynamicalFields`):

| Module | Lines | Proofs | Core Theorems Formalized |
| :--- | ---: | ---: | :--- |
| [`lean/PlanckToHubble/GaussAndRelay.lean`](lean/PlanckToHubble/GaussAndRelay.lean) | 919 | 21 pub | `kugelblitz_floor_identities`, `four_way_gauss_bekenstein_unification`, `weak_gravity_accessibility_bounds`, `cell_relay_planck_area_uniqueness`, `komar_gauss_uniquely_selects_profile1`, `stretched_horizon_root_exists_unique_and_enclosed`, `stretched_horizon_tolman_temperature_identity`, `canonical_uncertainty_invariance_and_mixed_frame_bound` |
| [`lean/PlanckToHubble/HorizonThermodynamics.lean`](lean/PlanckToHubble/HorizonThermodynamics.lean) | 1,406 | 23 pub | `hasDerivAt_raychaudhuriExpansion_ode`, `fubini_leading_raychaudhuri_and_clausius_mismatch`, `mveh_quadruple_cancellation_einstein`, `hubble_dual_saturation_and_landauer_bridge`, `hubble_planck_power_and_potential_census`, `horizon_average_marginal_equipartition_and_tperp`, `finset_holder_quarter_three_quarters`, `ckn_multiscale_subadditivity`, `conditional_em_bridge_closure`, `qci_and_fine_structure_geometric_bridge`, `qci_four_partitions_zitterbewegung_and_action_scale`, `large_numbers_and_vacuum_catastrophe_bridge`, `h1_saturation_ratio_epoch_scaling` |
| [`lean/PlanckToHubble/CosmologyAndRadiative.lean`](lean/PlanckToHubble/CosmologyAndRadiative.lean) | 1,057 | 18 pub | `hasDerivAt_weylHubble_and_deceleration`, `weyl_deSitter_kinematics`, `weyl_momentum_redshift_and_flatness`, `weyl_propagation_deceleration_and_unruh_gh`, `weyl_period_dilation_and_disk_skew`, `temporal_accel_drift_conformal_friedmann_bl_and_relaxation`, `hasDerivAt_weyl_isentropic_and_etherington`, `weyl_is_it_invariance_and_breaking_discriminants`, `rad_erasure_to_ckn_three_quarters_rpow`, `photon_sphere_strong_field_radiative_factor`, `asymptotic_reversibility_bound`, `merged_bijection_coproduct_sbni`, `reeb_wolf_decoherence_vs_erasure_split`, `grav_backpressure_shell_test_central_and_hawking_budget`, `huygens_spherical_shell_flux_conservation`, `deterministic_local_chsh_bound_and_tsirelson_gap` |

**Exact rational certificates & enclosures:** `PlanckToHubble` kernel-certifies (`88` `norm_num`) exact two-sided quartic root enclosures (`stretched_horizon_root_exists_unique_and_enclosed`), exact analytic interior-ordering and floor bounds (`schwarzschild_interior_analytic_ordering_and_unsquared_root`, `kugelblitz_floor_identities`, `weak_gravity_accessibility_bounds`, `asymptotic_reversibility_bound`), and exact Bell–CHSH sharpness/Tsirelson gap witnesses (`deterministic_local_chsh_bound_and_tsirelson_gap`), complemented by 220-digit `mpmath` stretched-horizon root verification in [`verification/planck_to_hubble_check.py`](verification/planck_to_hubble_check.py).

---

## Reproducing Checks & Building from Source

For exact commands to run the 659-check Python suite, `--strict` DAG audits across all three editions, Lean 4 build & kernel axiom audit, and LaTeX PDF compilation, see **[`verification/README.md`](verification/README.md)**.
