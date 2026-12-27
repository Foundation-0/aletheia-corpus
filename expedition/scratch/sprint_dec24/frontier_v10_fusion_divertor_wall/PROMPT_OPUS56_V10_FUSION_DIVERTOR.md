# Civilizational Breakthrough Strike V10: Tokamak Divertor Radiative Detachment & Thermal-Collapse (MARFE) Stability Wall

You are conducting a first-principles mathematical-physics and engineering breakthrough investigation into one of commercial fusion energy's sharpest unsolved operational bottlenecks: **coupled radiative divertor detachment vs thermal-instability collapse (MARFE) in high-heat-flux tokamaks** (`ITER`, `SPARC`, `DEMO`, `ARC`).
(`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, cap multiprocessing `<= 4` workers. ZERO RL/ML — pure analytical physics, exact rational interval certification, numerical PDE/ODE continuation, and Lean 4 formal proofs!)

## The Civilizational Bottleneck
In compact high-field tokamaks (`SPARC`-class `q_∥ ~ 1–5 GW/m²`) and burning-plasma reactors (`ITER`/`DEMO`-class `P_sep/R ~ 15–30 MW/m`), unmitigated parallel scrape-off-layer (SOL) heat flux melts tungsten divertor targets (`q_t,max <= 5–10 MW/m²`). Impurity seeding (N, Ne, Ar) radiates power via the Lengyel integral, driving **detachment** (`T_t <= 5 eV`), **but pushing impurity fraction $f_Z$ past a fold bifurcation triggers rapid X-point thermal collapse (MARFE) and plasma disruption!**

## Working Directory
Create and place all final deliverables in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/deliverable/`

## Research Objectives (Steelman, Exact-Operator Reduction & Certified Bounds)
1. **Exact Coupled Conduction-Radiation-Neutral Operator:**
   - Formulate the self-consistent 1D field-line energy balance (Spitzer-Härm electron thermal conduction $\kappa_0 T^{5/2} dT/ds = -q_∥$ with flux-limiting option, coupled to non-equilibrium coronal impurity radiation $n_e^2 f_Z L_Z(T)$ for N, Ne, Ar, hydrogenic ionization/recombination sinks, and pressure-loss / momentum-dissipation factor $f_{\mathrm{mom}}(T_t)$ along the divertor leg of connection length $L_∥$ and X-point-to-target leg length $L_{\mathrm{div}}$).
   - Derive the exact Lengyel integral & generalized **detachment-to-collapse stability operator** (exact Jacobian / fold-bifurcation condition $d q_{\mathrm{sep}} / d T_t = 0$ and X-point radiation-front position $s_X(q_∥, n_u, f_Z)$).
2. **Exact Bifurcation & Control-Window Theorems:**
   - Derive sharp analytical/exact-rational bounds on the **safe detached operating window** $\Delta f_Z / f_Z^*$ and upstream-density margin $\Delta n_u / n_u^*$ between the target heat-flux limit ($q_t \le q_{\max}$, $T_t \le 5\,\mathrm{eV}$) and the X-point MARFE collapse boundary!
   - Quantify the **exact trade-off across impurity species (N vs Ne vs Ar vs dual-species N+Ne / N+Ar seeding)** and magnetic leg geometry (**standard vertical target vs Super-X flux-expanded leg $f_R = R_t / R_X > 1$**): prove mathematically how much total flux expansion $f_R$ and dual-species spectral shaping widen the stable detachment window (or where a sharp diminishing-returns / core-dilution obstruction kicks in via $Z_{\mathrm{eff}}$!).
   - Test **transient ELM / power-step survival** (sudden $2\times$–$3\times$ jump in $q_∥$): derive the exact neutral-buffer / radiation-front reattachment threshold and prove when passive stability fails without active feedback!
3. **Exact-Rational Certification, Sensitivity & Tamper Controls:**
   - Build a clean pure-Python (stdlib + `fractions.Fraction` for certificates; `numpy`/`scipy` if needed via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` OR pure stdlib — prefer pure stdlib so it runs identically under system `python3 -I -B`, `-I -O -B`, and `-I -B -W error`!).
   - Compute full benchmark tables across `ITER`-like, `SPARC`-like, and `DEMO`-like parameter regimes (explicitly citing standard literature ranges for $L_Z(T)$ piecewise curves, $\kappa_0$, $q_∥$, $n_u$, $f_R$, and honest model limitations: 1D field-line vs 2D drifts/SOLPS-ITER!).
   - Emit exact rational interval certificates (`fractions.Fraction`) proving the window width, fold-point location, $Z_{\mathrm{eff}}$ core-dilution ceiling, and flux-expansion amplification law — plus `>= 10` tampered negative controls that MUST be rejected!
4. **Lean 4 Formal Verification (`DivertorStability.lean`):**
   - Formalize the core algebraic/analytic operator theorems in Lean 4 (Lengyel scaling monotonicity, flux-expansion window-widening inequality, dual-species convex-combination stability envelope, and exact fold-bifurcation / $Z_{\mathrm{eff}}$ obstruction theorems — ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
   - Verify with `lean` and `$HOME/.local/bin/leanchecker --fresh` (checking exact axioms printed!).
5. **Deliverables & Seals (`deliverable/`):**
   - `FUSION_DIVERTOR_STABILITY_REPORT.md` (honest Law-4 breakdown: `VERIFIED`, `PARTIAL`, `OBSTRUCTION`)
   - `FINDINGS.md` (`<=30L` executive summary with exact formulas & benchmark numbers)
   - `README.md` (reproduction instructions)
   - `divertor_solver.py` + `verify_divertor_certs.py` (0 bare `assert`s, verified 3-flag parity `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical `divertor_receipt.json`)
   - `DivertorStability.lean` + `lean_replay.txt`
   - `SHA256SUMS` (verified `sha256sum -c SHA256SUMS` exits 0).
