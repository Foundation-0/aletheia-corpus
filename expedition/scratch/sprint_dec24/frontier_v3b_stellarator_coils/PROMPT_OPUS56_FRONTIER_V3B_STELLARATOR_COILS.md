# Frontier Vertical Breakthrough V3b — Breaking the Stellarator Quasisymmetry vs. Modular Coil Complexity Wall (Clean Fusion Energy)

You are acting as a frontier theoretical plasma physicist, differential geometer, and computational magnetics inventor. Your mission is NOT a template verification wrapper: your mission is **genuine first-principles mathematical discovery and physical engineering invention** on one of civilization's highest-leverage open energy bottlenecks.

## The Open Civilizational Problem
Steady-state stellarators eliminate tokamak disruptions and current-drive recirculating power, making them one of the cleanest paths to practical fusion electricity. Their single greatest engineering and cost bottleneck (exemplified by Wendelstein 7-X's multi-year millimeter-tolerance 3D coil fabrication) is the **Quasisymmetry-vs-Coil-Complexity Pareto Wall**:
- Achieving precise quasisymmetry (QA or QH, keeping fast-alpha confinement and neoclassical ripple $\epsilon_{\text{eff}}^{3/2}$ small) typically forces tight 3D magnetic-axis torsion/curvature swings and high-order plasma shaping, which in turn drives modular coils into severe curvature spikes ($\kappa_{\max}$), tiny coil-to-plasma separation ($d_{\min}$), huge inter-coil Lorentz forces, and narrow manufacturing tolerances.
- Conversely, smooth low-curvature coils (planar/tilted TF coils + simple windowpane/dipole/saddle/planar-offset trim coils, or low-harmonic modular coils) typically break quasisymmetry at $O(\epsilon^2)$ (the classical **Garren–Boozer overdetermination obstruction**, 1991), destroying magnetic well stability ($V'' < 0$) or degrading omnigeneity at finite aspect ratio ($A \approx 4\text{--}8$).

## Your Frontier Mandate (Choose & Deliver Genuine Invention + Sharp Theory)
Work from first principles in **Garren–Boozer near-axis expansion (NAE) to $O(\epsilon^2)$**, **exact Frenet–Serret / Bishop-frame axis differential geometry**, and **explicit 3D Biot–Savart finite-coil magnetic field evaluation + field-line tracing** in Python (`numpy`/`scipy` available in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, plus exact rational/SymPy symbolic proofs for algebraic identities and bounds):

1. **Exact Analytic Obstruction & Structural Invention (Near-Axis Theory to $O(\epsilon^2)$):**
   - Derive from scratch (and verify symbolically/algebraically in code) the coupled Garren–Boozer first-order Riccati equation ($\sigma'(\phi)$) and second-order compatibility / quasisymmetry-breaking residual ($X_{20}, Y_{20}, B_{2c}, B_{2s}$) as explicit functionals of the 3D magnetic axis curve $\mathbf{r}_0(\phi)$ (curvature $\kappa(\phi)$, torsion $\tau(\phi)$), $\bar{\eta}$, $B_0$, and field-period count $N_{\text{fp}} \in \{2, 3, 4\}$.
   - Prove a **sharp quantitative structural theorem** (or exact variational trade-off invariant) linking the axis bending/torsion energy ($\int \kappa^2 ds$, $\max \kappa$, $\max |\tau|$) and $O(\epsilon^2)$ quasisymmetry error $B_{20,\text{var}} = \max_\phi B_{20}(\phi) - \min_\phi B_{20}(\phi)$ vs magnetic well $V'' < 0$ (Mercier stability) and rotational transform $\iota_0$ (bounded away from low-order rationals $n/m$).
   - **Invent a concrete new geometric mechanism** to push past the naive Pareto front — for example:
     - *Piecewise-analytic / quasi-isodynamic-hybrid or multi-harmonic minimum-curvature axis families* with exact symmetry cancellation of the $O(\epsilon^2)$ $B_{20}$ variation, AND/OR
     - *Hybrid Planar-TF + Minimal-Harmonic Saddle/Windowpane/Dipole Coil Topology* (or ultra-low-harmonic smooth modular coils with explicit Biot-Savart current potentials on a winding surface) that achieves high-precision QA/QH ($< 1\%$ Boozer quasisymmetry error on a finite-aspect-ratio flux surface!) with **dramatically lower peak coil curvature, larger coil-to-plasma clearance, and gentler manufacturing-tolerance sensitivity** than standard high-harmonic Landreman–Paul-style modular coils!

2. **Real 3D Biot–Savart Coil Construction + Independent Field-Line & Flux-Surface Verification (ZERO Hand-Waving!):**
   - Construct explicit 3D closed coil filaments $\mathbf{x}_k(\theta)$ (Fourier harmonics, currents $I_k$) and compute the REAL 3D magnetic field $\mathbf{B}(\mathbf{x})$ via exact Biot–Savart integration (plus vectorized quadrature verified by convergence under $2\times$ quadrature refinement!).
   - Run **genuine 3D magnetic field-line tracing** (`scipy.integrate.solve_ivp` DOP853 at tight tolerances `rtol=1e-10, atol=1e-12`) for hundreds of toroidal transits to verify:
     - **Nested closed flux surfaces** (Poincaré cross-sections with quantified island widths / stochasticity check — NOT just a near-axis proxy!),
     - **Actual rotational transform profile $\iota(r)$** and shear,
     - **Actual Boozer / flux-surface $|B|(\theta, \phi)$ quasisymmetry residual** $f_{\text{QS}}$ directly measured from traced 3D field lines,
     - **Actual magnetic well $V'' < 0$** (specific volume $U = \oint dl/B$ decreasing radially outward!),
     - **Actual engineering coil metrics:** minimum coil-to-plasma distance $d_{\min}/R_0$, minimum coil-to-coil distance, maximum coil curvature $\kappa_{\max} R_0$, coil length, and **Monte Carlo manufacturing-perturbation robustness** (inject real millimeter-scale random 3D coil displacements and verify flux surfaces and quasisymmetry survive!).
   - Compare **head-to-head on identical code and tolerances** against a clean baseline modular-coil QA/QH configuration (same $N_{\text{fp}}$, same plasma volume / aspect ratio $A$, same target $B_0$) so any Pareto improvement (coil complexity, clearance, curvature, tolerance margin, or $f_{\text{QS}}$) is **100% real, apples-to-apples, and independently reproducible**!

3. **Exact Algebraic / Symbolic Verification + Lean 4 Blueprint:**
   - Independently verify every analytic near-axis invariant, Frenet–Serret identity, Garren–Boozer compatibility identity, and coil-complexity lower bound using exact symbolic/rational arithmetic (`SymPy` / `fractions.Fraction`).
   - Write a clean `THEOREM_AND_LEAN_BLUEPRINT.md` specifying the exact algebraic theorems ready for Round 2 formalization in Lean 4 and independent adversarial stress-testing by a separate peer!

4. **Strict Epistemic Honesty (Laws 3 & 4):**
   - Report exact measured numbers from your real 3D Biot–Savart field-line traces (NEVER extrapolate near-axis numbers as full-3D results; NEVER fabricate or gloss over island chains, magnetic hill $V'' > 0$, or coil-clearance failures!).
   - If a conjectured coil simplification hits a hard physical wall, **state the exact failure / counterexample quantitatively** and turn it into a certified obstruction bound!
   - Tag every result cleanly (`exact symbolic`, `converged 3D Biot-Savart DOP853`, `perturbation Monte Carlo`), with explicit scope limits (vacuum vs finite-$\beta$, fixed-boundary vs free-boundary, coil cross-section finite-build approximation).

## Workspace & Deliverables
Write all code, verification runners, coil JSON/data files, and reports under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3b_stellarator_coils/deliverable/`
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (has `numpy`, `scipy`, `sympy`; `CUDA_VISIBLE_DEVICES=""` is set — CPU-only!).
- Include:
  1. `near_axis_theory.py` (exact Garren–Boozer $O(\epsilon^2)$ solver + symbolic/exact invariant proofs),
  2. `coil_optimizer_and_biot_savart.py` (explicit 3D coil synthesis, head-to-head baseline vs invented topology, convergence checks, manufacturing tolerance Monte Carlo),
  3. `independent_fieldline_verifier.py` (ZERO-shared-code 3D Biot–Savart field-line tracer computing actual Poincaré surfaces, $\iota(r)$, $V''$, and $|B|$ quasisymmetry residual from raw coil coordinates JSON alone!),
  4. `run_all.py` (deterministic full reproduction + `SHA256SUMS` verification, keep total runtime clean and reasonable `<= 120s`),
  5. `THEOREM_AND_LEAN_BLUEPRINT.md`,
  6. `FINDINGS.md` (`<= 40` lines: exact breakthrough claims, quantitative head-to-head comparison table, certified obstructions/limits, exact file paths & `SHA256SUMS` digest).

Keep prose crisp, honest, concrete, with zero em-dashes (`—`) and zero `/home/` paths inside `deliverable/` docs. Aim for a genuine publishable-grade plasma physics & engineering advance!
