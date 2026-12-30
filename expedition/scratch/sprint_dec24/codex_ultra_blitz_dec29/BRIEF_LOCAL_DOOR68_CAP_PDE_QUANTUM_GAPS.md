# Door 68 — Zero-Float Computer-Assisted Proofs (CAP) in Nonlinear PDEs & Quantum Many-Body Physics: Exact-Rational Radii-Polynomial Equilibria (Kuramoto–Sivashinsky, Swift–Hohenberg, 2D Kolmogorov Navier–Stokes), Exact Knabe/Anderson Quantum Spin-Lattice Energy & Spectral-Gap Lower Bounds, and Pure-`Init` Lean 4 `RadiiPolynomial.lean`

**Environment & Rules:**
- **CPU-ONLY!** ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`). Do NOT invoke `lake build` or `leanchecker` here (write `RadiiPolynomial.lean` cleanly as pure-`Init` Lean `v4.37.1` `uncompiled_source` for our dedicated `--pool lean` compiler worker).
- **Zero-Float-Trust Exact Rational Arithmetic (Law 3):** Every PDE existence radius ($Y_0, Z_0, Z_1, Z_2 \in \mathbb{Q}_{\ge 0}$), every Lyapunov absorbing-ball SOS decomposition ($Q = L D L^T$ with strictly positive rational pivots), and every quantum many-body ground-state energy & Knabe/Gosset–Mozgunov spectral-gap lower bound ($H_{\text{sub}} - e_0 I = L D L^T \succeq 0$ or $H_{\text{sub}}^2 - \gamma H_{\text{sub}} = L D L^T \succeq 0$ in exact $\mathbb{Q}$!) MUST be verified in exact rational arithmetic (`fractions.Fraction` / `int`) with **ZERO floating-point trust**!
- **Honest Novelty Accounting (Law 4):** Clearly distinguish `N0` (first self-contained exact-$\mathbb{Q}$ machine-checkable CAP/SOS verification reproducing known benchmarks), `N1` (strict new exact-rational energy/gap lower bound on frustrated 1D/2D spin lattices or strict sharper exact-rational PDE existence enclosure / absorbing-ball bound), and `OBSTRUCTION` (proved barrier where finite-size Knabe or finite-mode Galerkin fails).
- **R4 Parity & Negative Mutation Suite:** Every verifier must pass `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `0` bare `assert`s and a comprehensive negative mutation suite proving every tampered rational certificate, radius, or Cholesky pivot is rejected.

---

## Mission: Three Deep Pillars Bridging Pure Analysis, Nonlinear PDEs, and Quantum Condensed-Matter Physics

### Pillar A — Zero-Float Radii-Polynomial Computer-Assisted Proofs (CAP) for Nonlinear PDE Equilibria & Chaotic Absorbing Balls
1. **Exact-Rational Radii-Polynomial Certification in Fourier $\ell^1_\nu$ Banach Algebra:**
   - Implement a rock-solid, self-contained **pure-`Fraction` Banach-algebra $\ell^1_\nu$ Radii-Polynomial Verifier** proving rigorous existence and local uniqueness of true infinite-dimensional PDE solutions $u^* \in \ell^1_\nu$ inside a certified ball $\|u^* - \bar{u}\|_{\ell^1_\nu} \le r_*$ with $r_* \in \mathbb{Q}_{>0}$ via exact inequalities:
     $$p(r) = Y_0 + (Z_0 + Z_1 - 1) r + Z_2 r^2 < 0$$
     (including exact rational bounds on the infinite Fourier tail truncation $k > N$!).
   - Certify non-trivial infinite-dimensional steady-state solutions across **three flagship nonlinear PDEs**:
     1. **1D Kuramoto–Sivashinsky (KS) equation** ($\nu u_{xxxx} + u_{xx} + u u_x = 0$ on $[0, 2\pi]$, odd periodic boundary conditions) across multiple bifurcation regimes ($\nu = 1/4, 1/8, 1/16, 1/32, \dots$ — tracking cellular/multimodal steady states into the chaotic turbulence-onset regime!).
     2. **1D Swift–Hohenberg (SH) pattern-formation equation** ($-(1 + \partial_x^2)^2 u + \mu u + \nu_2 u^2 - u^3 = 0$) with explicit exact-rational localized/periodic equilibria!
     3. **2D Incompressible Steady Navier–Stokes / Kolmogorov Flow** ($\nu \Delta \omega - J(\psi, \omega) = f$ in vorticity-streamfunction Fourier modes on $\mathbb{T}^2$) — certifying a genuine non-trivial 2D steady Navier–Stokes solution beyond the laminar shear instability threshold with **zero floating-point trust**!
2. **Exact-Rational SOS Global Absorbing-Ball & Dissipation Bounds for Lorenz-63 / Lorenz-96 (`8D`):**
   - Certify exact rational polynomial Lyapunov functions $V(x)$ proving $\dot{V}(x) \le -\epsilon (\|x\|^2 - R^2)$ via exact $LDL^T$ SOS decompositions in $\mathbb{Q}[x]$, giving certified zero-float bounds on the global attractor radius and time-averaged enstrophy/dissipation!

### Pillar B — Exact-Rational Quantum Many-Body Ground-State Energy & Spectral-Gap Lower Bounds (Anderson–Knabe–Gosset–Mozgunov & Local SOS Duals)
- **Why this matters:** Certifying rigorous lower bounds on ground-state energy density $e_0$ and spectral gaps $\gamma > 0$ of interacting quantum spin systems in the **thermodynamic limit ($N \to \infty$)** is a grand challenge of quantum condensed-matter physics (high-$T_c$ materials, quantum spin liquids, topological order, fault-tolerant quantum memories)!
- **Zero-Float Thermodynamic-Limit Operator Method:**
  - By **Anderson's decomposition** ($H = \sum_c h_c \implies E_0/N \ge \lambda_{\min}(h_c)$) and **variational dual decomposition** ($H = \sum_c (h_c + g_c)$ with $\sum_c g_c = 0$, optimizing Hermitian zero-sum edge/plaquette transfer terms $g_c$ to maximize $\lambda_{\min}(h_c + g_c)$!), ANY finite cluster matrix $M = h_c + g_c - e_{\text{LB}} I$ factored as exact rational **$M = L D L^T$ with strictly positive rational pivots $D > 0$** gives an **UNCONDITIONAL, ZERO-FLOAT, THERMODYNAMIC-LIMIT ($N \to \infty$) GROUND-STATE ENERGY LOWER BOUND!**
  - Similarly, by the **Knabe (1988) & Gosset–Mozgunov (2016) Finite-Size Spectral-Gap Criteria** for frustration-free local Hamiltonians (e.g., **AKLT spin-1 chain**, **Majumdar–Ghosh**, **2D AKLT on hexagonal/square lattices**, **1D/2D generalized spin-1/2 & spin-1 frustration-free chains**), an exact rational $LDL^T$ certificate of $H_n^2 - \gamma_n H_n \succeq 0$ on a finite open-boundary segment of length $n$ yields an **EXACT THERMODYNAMIC-LIMIT SPECTRAL GAP LOWER BOUND $\gamma_\infty > 0$**!
- **Concrete High-Payoff Targets:**
  1. **1D & 2D Antiferromagnetic Heisenberg ($S = 1/2$) & Frustrated $J_1$-$J_2$ Models** (1D chain exact Bethe ansatz $e_0 = 1/4 - \ln 2 \approx -0.443147$, 1D $J_1$-$J_2$ across $J_2/J_1 \in [0, 1]$, **2D Square Lattice Heisenberg**, **2D Triangular Lattice**, **2D Kagome Lattice**, **2D Honeycomb Lattice**, and **2D Square $J_1$-$J_2$ at maximal frustration $J_2/J_1 = 0.5$**!): push optimized zero-sum cluster/plaquette/edge-transfer duals (4-, 6-, 8-, 10-, 12-site symmetry-reduced clusters!) + exact rational $LDL^T$ certificates! Compare tightly against published Anderson / Barthel–Hübener / Baumgratz–Plenio / Kull–Schuch / Wang–Hastings thermodynamic-limit lower bounds!
  2. **1D & 2D Frustration-Free Spectral Gaps (Knabe & Gosset–Mozgunov):** Certify exact rational thermodynamic-limit spectral-gap lower bounds $\gamma_\infty > 0$ for the **1D AKLT spin-1 chain** (pushing $n$ to tighten $\gamma_\infty$ via Gosset–Mozgunov weighted subsystem projectors!) and **2D frustration-free spin models** (testing exact Knabe threshold crossing in $\mathbb{Q}$)!

### Pillar C — Pure-`Init` Lean 4 Kernel (`RadiiPolynomial.lean`, `uncompiled_source`)
Write a clean, self-contained pure-`Init` Lean 4 (`v4.37.1`, `import Init` only, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`) module `RadiiPolynomial.lean` proving:
1. Exact **Abstract Radii-Polynomial Contraction Inequality** over ordered rings/rationals: if $Y_0 \ge 0, Z_0 \ge 0, Z_1 \ge 0, Z_2 \ge 0$ and $Y_0 + (Z_0 + Z_1 - 1) r + Z_2 r^2 < 0$ for $r > 0$, then $Z_0 + Z_1 + 2 Z_2 r < 1$ (if $Z_2 r^2$ quadratic margin holds, strictly contractive factor $\kappa < 1$) and self-map bound $Y_0 + (Z_0 + Z_1 + Z_2 r) r < r$!
2. Exact **Anderson Zero-Sum Thermodynamic-Limit Lower-Bound Theorem** (finite sum of Hermitian/symmetric operators + zero-sum transfer operators preserves total operator and bounds ground-state expectation from below by the minimum cluster bound!).
3. Exact **Knabe Finite-Size Spectral-Gap Inequality** (proving algebraically that $H_n^2 \ge \gamma_n H_n$ on $n$-site subchains implies the infinite-chain spectral gap $\gamma_\infty \ge \frac{n-1}{n-2}(\gamma_n - \frac{1}{n-1})$ when $\gamma_n > \frac{1}{n-1}$!).
*(Leave `RadiiPolynomial.lean` syntactically pristine as `uncompiled_source` — do NOT run `lake` here!)*

---

## Deliverables (write ALL inside current working directory)
1. `DOOR68_CAP_PDE_QUANTUM_GAPS_REPORT.md` — concise, rigorous report with exact tables of every certified PDE solution radius, Lorenz SOS absorbing ball, quantum spin-lattice thermodynamic-limit lower bound & Knabe spectral gap, live literature comparison, `N0`/`N1`/`OBSTRUCTION` verdicts, and `file:line` pointers.
2. Exact zero-float verifiers + negative mutation suite:
   - `verify_cap_pde_exact.py` (exact `Fraction` $\ell^1_\nu$ Radii-Polynomial verifier + SOS Lyapunov verifier)
   - `verify_quantum_bounds_exact.py` (exact `Fraction` Anderson zero-sum cluster $LDL^T$ verifier + Knabe/Gosset–Mozgunov exact gap verifier)
   - `run_r4.py` -> `R4.txt` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s + mutation suite)
3. Exact rational certificate artifacts (`certificates/pde/*.json`, `certificates/quantum/*.json`, `results/summary.csv`).
4. `RadiiPolynomial.lean` (`uncompiled_source`, pure-`Init` Lean `v4.37.1`, `0 sorry`, `0 axiom`).
5. `SHA256SUMS` (100% verified via `sha256sum -c SHA256SUMS`).
