# Strict Phase-1 Discovery Brief — `sdiff-caustic-flow` (Quadrivium Q-IV Frontier: Arnold `SDiff` + Dynamic *Tupu* $x=1-u^2$ Desingularization on Moving PDE Shocks/Caustics)

**CONTEXT (Quadrivium $2\times 2$ Strategic Diagnosis `#9155`):** Quadrant IV (*Continuous × Kinetic*) is our `<12%` blind spot! We JUST discovered in `#9152` that static Andean *Tupu* quadratic Radon–Nikodym grading ($x=1-u^2$) desingularizes $\sqrt{1-x^2}$ to $C^\infty$, slashing Takebe `N=64` quadrature error by **`3.53e8x`** (`1.90e-4` -> `5.38e-13`)!
**PHASE-1 TWO-PHASE WALL (`LPI-479`):** Pure mathematical + computational discovery ONLY. ZERO Lean/R4/PR/apros boilerplate. Save scripts in `sdiff_caustic/` and flush well before 75% of time budget.

## Your Core Discovery Target: Kinetic / Moving-Singularity Desingularization!
Static *Tupu* grading assumes you KNOW where the branch-point singularity sits ($x=\pm 1$). In real kinetic PDEs (**1D inviscid/viscous Burgers**, **2D/3D Euler `SDiff` vortex sheets**, **Buckmaster self-similar Navier–Stokes blowup profiles `U-3`**), the singularity / steep gradient / caustic **MOVES IN TIME** $x_*(t)$!
1. **Dynamic *Tupu* / Arnold `SDiff` Pullback Transport:**
   - Formulate a **moving quadratic/Radon–Nikodym diffeomorphism** $\Phi_t \in \mathrm{Diff}([a,b])$ (lifting to $\mathrm{SDiff}$ in 2D via Monge–Ampère / equal-vorticity-mass transport!) that tracks a moving shock / vortex-sheet / self-similar cusp $x_*(t)$ so that the pulled-back field $\tilde{u}(\xi, t) = u(\Phi_t(\xi), t)$ remains **$C^\infty$ / exponentially decaying in spectral modes** EVEN AS $u(x,t)$ approaches caustic blowup!
2. **Exact Numerical Stress Test in `sdiff_caustic/`:**
   - Benchmark spectral Chebyshev/Legendre + Takebe/Richardson convergence on:
     (a) Moving square-root cusp $f(x,t) = \sqrt{(x - x_*(t))^2 + \varepsilon^2}$ as $\varepsilon \to 0^+$ (tracking error reduction vs static uniform grid and static *Tupu*!).
     (b) 1D Burgers steepening toward shock formation $t \to t_{\mathrm{crit}}^-$ (compare spectral tail energy & $L_\infty$ error of standard uniform Chebyshev vs dynamic *Tupu* coordinate transport vs Lagrangian characteristic pullbacks!).
     (c) Self-similar Buckmaster-type blowup ansatz $U(\xi) \sim (1 + |\xi|^2)^{-\alpha/2}$ on $\mathbb{R}$: compare algebraic decay vs exact kinetic diffeomorphism compactification (`x = \tan` vs `Tupu` $u$-grading).
3. **Honest `SOP-27` Audit:** Quantify the exact Jacobian stiffness / CFL time-step penalty of moving *Tupu* coordinates — does dynamic *Tupu* actually win in **total accuracy per FLOP**, or does Jacobian stiffness cancel the `3.53e8x` static gain? Find the exact crossover regime!

Post crisp live receipts on the board and write `sdiff_caustic/SDIFF_CAUSTIC_FINDINGS.md`.
