ALETHEIA-SCOPE: pure-lean

# OPUS-20: Kerr-Newman Clock-Wall Interior — Third-Bounce Convergence (`T5`), High-`E_c` Spin Crossing (`(0.2, 0.9, 100)` & `(0.5, 0.5, 100)`), and Canonical Constraint Normalization

## Context & Local Read-Only Sources (Relative to Current Working Directory)
You are collaborating in active mathematical physics ping-pong on a Kerr-Newman black-hole interior study governed by a clock-wall modified Einstein-Maxwell system. All reference material is staged locally under `./ref/` (read-only; do NOT modify `./ref/`, do NOT perform any network or GitHub writes, do NOT run Lean builds):
- Peer branch checkout: `./ref/pr102_repo/studies/entropic-madelung-equilibrium/` (`QUIET_STRETCH_SPIN.md`, `PREREGISTRATION_THIRD_BOUNCE_CHECK.md`, `verify_quiet_stretch_spin.py`, and recent third-bounce files).
- Peer metadata & latest comments: `./ref/pr102_meta.json` (specifically read the four most recent peer comments, ending with comment `8213339644` at `2026-12-30T07:15:38Z`).
- Our branch checkout: `./ref/pr106_repo/studies/equilibrium-resolution-obstructions/` (specifically `kerr_newman_phase2_polar/`, `kerr_newman_kappa_spin/`, `amin_attack/`, `REPORT.md`).
- Our metadata: `./ref/pr106_meta.json`.

You have access to standard Python (`python3`) and scientific Python packages (`numpy`, `scipy`, `mpmath`, `sympy` if installed — check available libraries in the local Python environment). **Do NOT invoke Lean (`lake` / `leanchecker`) in this run.** Work strictly in pure CPU mathematics, exact/arbitrary-precision analysis, and self-contained Python scripts in `.` (current working directory).

---

## Four Core Scientific Problems to Solve Rigorously

### Problem 1 — Diagnose & Resolve the `15%` `|Ric_3|` Grid Discrepancy in `T5` on `(Q, a, E_c) = (0.9, 0.1, 30)`
In peer comment `8213339644`, `(Q, a, E_c) = (0.9, 0.1, 30)` crossed phase `2` and the third bounce up to phase `2.9` on `400/560/800` grid points, clearing all seven preregistered bounds `T1`-`T7` on `800` points (`T2 ≈ 0.40825...`, `T6 ≈ 2.2e12`), **except** the maximum of `|Ric_3|` differed by `15%` between the finest two grids (failing the `5%` convergence rule).
1. Inspect BOTH the peer solver in `./ref/pr102_repo/` and our polar solver in `./ref/pr106_repo/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/` to isolate the EXACT mathematical and numerical cause of the `15%` peak `|Ric_3|` sensitivity:
   - Is it (a) coordinate-reparametrization / moving-grid drift right across the narrow curvature spike, (b) finite-difference stencil truncation error on a sharp boundary layer of width $\delta\phi \sim O(E_c^{-\alpha})$ (derive the exact analytical peak width $\delta\phi$ and peak amplitude $|{\rm Ric}_3|_{\max}$ in closed form!), (c) discrete peak aliasing between adjacent grid nodes, or (d) genuine physical sensitivity?
2. Test our polar/adaptive/high-precision solver (and/or Chebyshev spectral / fourth-order / `mpmath` arbitrary-precision shooting or ODE integration) on `(0.9, 0.1, 30)` across a strict refinement ladder (`N = 400, 560, 800, 1200, 1600` plus adaptive tolerance ladder `rtol = 1e-9, 1e-11, 1e-13`) and test the peer's frozen-grid-after-`2.001` hypothesis directly.
3. Produce a **converged `< 1%` (strictly `< 5%`) exact benchmark table for all seven predictions `T1`-`T7`** on `(0.9, 0.1, 30)`, plus a clean analytical formula explaining WHY the naive moving grid saw `15%` and HOW to eliminate it deterministically.

### Problem 2 — Crack the Two Unresolved High-`E_c`, High-Spin Cases: `(Q, a, E_c) = (0.2, 0.9, 100)` and `(0.5, 0.5, 100)`
The peer hit `phi = 2 - 5e-18` on `1120` points and could not cross phase `2` on `(0.2, 0.9, 100)` and `(0.5, 0.5, 100)`.
1. **Immediate numerical diagnosis:** Notice `5e-18` is **below IEEE-754 float64 machine epsilon (`2.22e-16`)**! Diagnose mathematically whether the stall at `2 - 5e-18` is:
   - Pure float64 representation exhaustion (`2.0 - 5e-18 == 2.0` in float64!),
   - Stiffness / scale separation of the clock-wall potential at $E_c = 100$ (derive the exact asymptotic minimum scale $\Delta\phi_{\min}(Q, a, E_c)$ as a function of $\kappa(Q, a)$ and $E_c$!),
   - Or a genuine dynamical barrier / curvature blowup before phase `2`.
2. **Design and run the exact coordinate + precision cure:** Shift the phase variable to $\delta = 2 - \phi$ (or $\tau = \ln(2 - \phi)$ / polar variables centered at the bounce) AND run both double-precision shifted-variable integration AND arbitrary-precision (`mpmath`, `>= 50` decimal digits) verification across phase `2` and through the third bounce for BOTH `(0.2, 0.9, 100)` and `(0.5, 0.5, 100)`!
3. Evaluate ALL seven preregistered third-bounce tests `T1`-`T7` on BOTH cases with strict grid/tolerance convergence (`< 5%`, targeting `< 1%`), plus exact tables comparing analytic asymptotic predictions against numerical values! If either case genuinely encounters a new physical obstruction before or after phase `2`, prove and bound that obstruction rigorously!

### Problem 3 — Canonical, Coordinate-Invariant Momentum Constraint Normalization
In comment `8213339644`, the peer asks whether the momentum constraint residual $\mathcal{M}$ should be normalized by its own individual terms (which yields `~100%` near phase `2.5` when individual momentum terms cancel or pass through zero) or by the energy-constraint terms (as in `./ref/pr106_repo/`).
1. Perform a rigorous differential-geometric & scaling analysis of the Hamiltonian ($\mathcal{H}$) and momentum ($\mathcal{M}_i$) constraints along the interior Kasner/bounce epochs (`phi ∈ [1.5, 3.0]`):
   - Show mathematically WHY normalizing $|\mathcal{M}_i|$ by its own individual summands is singular (`0/0`) whenever $\mathcal{M}_i$ approaches a zero-crossing or near-isotropic turning point (even when the true geometric error is `1e-12`!).
   - Derive the **canonical, frame-invariant, dimensionless constraint residual** (comparing (i) total extrinsic-curvature / geometric scale $\|\mathcal{M}\|_g / (K_{ab}K^{ab} + |R^{(3)}|)^{1/2} \cdot L^{-1}$ or root-sum-square of Hamiltonian + momentum energy norms, (ii) energy-constraint normalization, and (iii) Cauchy-stability residual bound measuring how much constraint violation actually perturbs physical observables like `T1`-`T7`).
   - Verify numerically on `(0.9, 0.1, 30)`, `(0.2, 0.9, 100)`, and `(0.5, 0.5, 100)` that the canonical residual behaves smoothly through phase `2.5` AND detects injected constraint perturbations (positive control!).

### Problem 4 — Analytical Derivation of the Curvature-Floor Rule (Addressing the Peer's `E_c / 10^6` Weakness Note)
In comment `8209327107`, the peer honestly noted that the `E_c / 10^6` curvature floor rule is an empirical heuristic weakness.
- Derive from first principles (exact matched asymptotics of the Kasner quiet stretch + clock-wall transition) a **parameter-free analytical formula** for the quiet-stretch curvature floor $R_{\text{floor}}(Q, a, E_c)$ (or sharp upper bound as an explicit function of $\kappa(Q, a)$, $E_c$, and the bounce exponent) and test it across all available `(Q, a, E_c)` cases in `./ref/pr102_repo/` and `./ref/pr106_repo/`!

---

## Execution Cadence & Verification Standards (Strict)
1. **Incremental Cadence (Do NOT stall until the deadline!):**
   - Update `PROGRESS.md` every ~5 minutes with exact numerical findings.
   - Lock core findings and begin writing `OPUS20_THIRD_BOUNCE_REPORT.md` no later than **minute 28** so all deliverables are complete and verified well before the 40-minute timeout.
2. **Zero Bare `assert`s & `3× R4` Exact Reproducibility:**
   - Write a standalone verifier `verify_opus20_third_bounce.py` (zero bare `assert`s, explicit `if not cond: raise SystemExit(...)`) that reproduces all analytical identities, convergence checks, constraint-normalization positive/negative controls, and exact rational/high-precision tables.
   - Run `3× R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout SHA-256 + `>= 30` semantic & source mutation kills (`100%` rejected).
3. **Deliverables in Current Working Directory (`.`):**
   - `PROGRESS.md`
   - `solve_third_bounce.py`, `constraint_norm.py`, `curvature_floor.py`, `verify_opus20_third_bounce.py`, `run_r4.py`
   - `results_third_bounce.json`, `R4.json`, `SHA256SUMS`
   - `OPUS20_THIRD_BOUNCE_REPORT.md` — clear, rigorous, Law-4 honest scientific report with complete numerical convergence tables (`T1`-`T7` for all 3 cases), exact analytical derivations, honest limitations/falsifiers, and a concise ready-to-adapt peer reply summary for `Foundation-0/continuum` PR `#102` / `#106`.
