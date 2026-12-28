# Pure Mathematics & Formal Verification (`Init`-Only Lean 4.37.1): Exact Discrete Hodge–Helmholtz Decomposition, Combinatorial Laplacians, Expander Mixing, Spectral Barriers & Discrete Conservation Laws

You are building an independent, self-contained, zero-Mathlib (`Init`-only Lean 4.37.1) pure-mathematics formalization and exact rational certificate-verification study for `[REDACTED_SECRET:private_org_ref]` (`studies/discrete-hodge-spectral-expanders/`).

## Pure-Math Scope (Strictly Classical Algebraic Topology, Spectral Graph Theory & Linear Algebra over $\mathbb{Q}$)
Formalize from first principles (`Init`-only Lean 4.37.1, ZERO Mathlib, ZERO `sorry`/`axiom`/`admit`/`unsafe`/`implemented_by`/`extern`/`native_decide`), paired with an independent exact rational (`fractions.Fraction` / `int` ONLY, ZERO floats!) Python stdlib verifier + mutation test suite across five unified pillars:

1. **Exact Simplicial Chain/Cochain Complexes & Discrete Hodge–Helmholtz Decomposition over $\mathbb{Q}$:**
   - Oriented finite 2-dimensional simplicial complexes $(V, E, F)$ with boundary/coboundary operators $d_0 : C^0 \to C^1$ (gradient), $d_1 : C^1 \to C^2$ (curl), adjoints $d_0^\top$ (negative divergence) and $d_1^\top$ (co-curl), proving the exact chain identity $d_1 \circ d_0 = 0$ (`curl(grad f) = 0`) and $d_0^\top \circ d_1^\top = 0$ (`div(cocurl g) = 0`).
   - Exact combinatorial Hodge Laplacians: $L_0 = d_0^\top d_0$ (graph Laplacian on 0-cochains) and $L_1 = d_0 d_0^\top + d_1^\top d_1$ (1-form Hodge Laplacian on edges), proving exact positive semi-definiteness $\langle f, L_0 f \rangle = \|d_0 f\|^2 \ge 0$ and $\langle \omega, L_1 \omega \rangle = \|d_0^\top \omega\|^2 + \|d_1 \omega\|^2 \ge 0$, symmetry, and exact harmonic characterization $\ker(L_1) = \ker(d_0^\top) \cap \ker(d_1)$!
   - **Exact Discrete Hodge–Helmholtz Orthogonal Decomposition Theorem:** For any 1-cochain $\omega \in C^1$, the three subspaces $\operatorname{im}(d_0)$ (gradient / exact), $\operatorname{im}(d_1^\top)$ (curl / co-exact), and $\ker(L_1)$ (harmonic / circulation modes) are pairwise orthogonal, yielding an exact Pythagorean energy identity $\|\omega\|^2 = \|\omega_{\mathrm{grad}}\|^2 + \|\omega_{\mathrm{curl}}\|^2 + \|\omega_{\mathrm{harm}}\|^2$, with exact verified rational decompositions and Betti-number witnesses:
     - Filled triangle ($K_3$ with 2-simplex: $\beta_0 = 1, \beta_1 = 0$, zero harmonic flows!);
     - Hollow cycle ($C_4$ / $C_5$ with no 2-simplices: $\beta_0 = 1, \beta_1 = 1$, explicit nonzero harmonic flow orthogonal to all gradients!);
     - Tetrahedron boundary ($\partial \Delta^3$: $\beta_0 = 1, \beta_1 = 0, \beta_2 = 1$) vs punctured tetrahedron (explicit curl vs harmonic separation!).

2. **Exact Combinatorial Equilibrium, Kirchhoff Conservation & Discrete Dissipation Laws:**
   - Prove exact discrete conservation $\sum_{v \in V} (L_0 f)_v = 0$ (zero net flux), exact Dirichlet energy minimization (harmonic/equilibrium potential minimizes $\frac{1}{2}\langle f, L_0 f\rangle$ over fixed boundary values, and the equilibrium condition $L_0 f = 0$ on interior vertices is equivalent to the discrete mean-value / zero-net-force balance!), and exact uniqueness of the equilibrium potential on connected graphs with nonempty boundary.
   - Prove the exact **Discrete Rayleigh Contraction / Heat-Semigroup Decay Theorem** for lazy random-walk / gradient-flow step $f_{t+1} = (I - \eta L_0) f_t$: for any step size $0 < \eta \le 1/\lambda_{\max}$, energy strictly contracts on $\mathbf{1}^\perp$ whenever $L_0$ has positive spectral gap $\lambda_2 > 0$, with exact rational bound $\| (I - \eta L_0) g \|^2 \le (1 - \eta \lambda_2)^2 \|g\|^2$ (or exact quadratic form bound $\langle g, L_0 g \rangle \ge \lambda_2 \|g\|^2 \implies \langle (I-\eta L_0)g, (I-\eta L_0)g \rangle \le \dots$, checking the exact sharp condition on $\eta$!).
   - Prove exact **Rayleigh Monotonicity** for effective conductance / Dirichlet energy: adding an edge (increasing conductance $c_e \ge 0$) can only increase or preserve minimum Dirichlet energy for fixed boundary potentials, and prove an exact **Braess-style / non-monotone counterexample boundary** separating linear Kirchhoff networks (where monotonicity holds unconditionally!) from nonlinear/routing settings if helpful, or exact sharp witness on the Wheatstone bridge!

3. **Exact Spectral Graph Theory: Expander Mixing Lemma & Cheeger Conductance Inequality:**
   - For any finite $d$-regular graph $G = (V, E)$ with adjacency matrix $A$, prove:
     - Constant vector $\mathbf{1}$ is an exact eigenvector with eigenvalue $d$, and every vector $x \perp \mathbf{1}$ satisfies $|\langle x, A y \rangle| \le \lambda \|x\| \|y\|$ (in exact rational squared form $\langle x, A y \rangle^2 \le \lambda^2 \|x\|^2 \|y\|^2$) whenever $A|_{\mathbf{1}^\perp}$ has spectral bound $\lambda$ (i.e. $\lambda^2 I - A^2 \succeq 0$ on $\mathbf{1}^\perp$!).
     - **Exact Expander Mixing Lemma (Squared Rational Form — ZERO square roots needed!):** For ALL subsets $S, T \subseteq V$,
       $$\left( |E(S, T)| - \frac{d |S| |T|}{n} \right)^2 \le \lambda^2 |S| |T| \left(1 - \frac{|S|}{n}\right) \left(1 - \frac{|T|}{n}\right) \le \lambda^2 |S| |T|$$
       (prove the sharper $(1 - |S|/n)(1 - |T|/n)$ form directly via orthogonal projection $1_S = \frac{|S|}{n}\mathbf{1} + x_S$, $1_T = \frac{|T|}{n}\mathbf{1} + x_T$!).
     - **Exact Hoffman Independence Bound:** For any independent set $I \subseteq V$ in a $d$-regular graph whose minimum eigenvalue satisfies $A + \mu I \succeq 0$ (i.e. $\lambda_{\min} \ge -\mu$ with $\mu > 0$), prove $|I| \le \frac{n \mu}{d + \mu}$ exactly over $\mathbb{Q}$! Verify sharpness on $K_n$, $K_{m,m}$, Petersen graph ($n=10, d=3, \lambda_{\min}=-2 \implies \alpha \le 4$, attained!), and hypercube $Q_3$!
     - **Exact Easy Cheeger Bound:** For every non-empty proper cut $S \subset V$ with $0 < |S| \le n/2$, prove the exact rational conductance lower bound $\phi(S) = \frac{|\partial S|}{d |S|} \ge \frac{\lambda_2}{2d}$ (and sharp $(1 - |S|/n)$ refinement $\frac{|\partial S|}{|S|(1-|S|/n)} \ge \lambda_2$!).

4. **Exact Alon–Boppana / Ramanujan Spectral Ceiling & Explicit Verified Expanders:**
   - Prove the exact **Finite Alon–Boppana Trace / Test-Function Obstruction** over $\mathbb{Q}$ (e.g., via exact finite-radius spherical-shell test functions or trace of $A^2, A^4$ on $d$-regular graphs, giving explicit unconditional lower bounds on $\lambda(G)^2$ as a function of $(n, d)$ and girth/diameter, e.g., the elementary variance bound $\lambda^2 \ge \frac{d(n-d)}{n-1}$ for all non-complete $d$-regular graphs and the exact diameter/radius-2 Alon–Boppana sharpening!). Check every constant carefully before proving!
   - Construct and formally verify concrete canonical $d$-regular graphs in Lean (`Init`-only) with exact rational spectral-gap / Ramanujan certificates ($\lambda^2 \le 4(d-1)$):
     - **Petersen Graph** ($n = 10, d = 3$): exact eigenvalues $\{3^1, 1^5, (-2)^4\}$, $\lambda = 2 \le 2\sqrt{2}$ ($\lambda^2 = 4 \le 8 = 4(d-1)$ — Ramanujan!), exact girth $5$, exact Hoffman bound $\alpha(G) = 4$!
     - **Complete Graph $K_n$** & **Hypercube $Q_3$** ($n = 8, d = 3$, bipartite: $\lambda_{\min} = -3$, non-trivial non-bipartite spectrum $\{1^3, (-1)^3\}$, exact spectral gap $\lambda_2 = 2$, exact Cheeger cut ratio!).
     - **Explicit Non-Expander / Bottleneck Separation Witness** (two $K_4$ cliques joined by a single bridge or 2-edge dumbbell, $n=8$): prove exact small conductance $\phi(S)$ and explicit Rayleigh quotient upper bound certifying weak expansion, contrasted cleanly against the Petersen expander!

5. **Exact Consensus / Synchronization Latency Lower Bound from Spectral Gap:**
   - Connect Pillar 2 (discrete Laplacian gradient flow) and Pillar 3 (spectral gap $\lambda_2$): prove an exact rational lower bound on worst-case rounds $t$ required for linear local-averaging consensus $x_{t+1} = (I - \eta L_0) x_t$ to contract disagreement $\|x_t - \bar{x}\mathbf{1}\|^2$ by factor $\epsilon$, controlled strictly by the spectral gap $\lambda_2$ (and spectral condition ratio $\lambda_{\max}/\lambda_2$!), demonstrating mathematically why expander topologies achieve logarithmic consensus latency while low-conductance bottleneck graphs suffer quadratic/bottleneck slowdown!

## Engineering, Verification & Packaging Standards (Strict)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md` and `FINDINGS.md`.
2. Build deliverable cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/deliverable/`:
   - `lean-toolchain`: `leanprover/lean4:v4.37.1`
   - `lakefile.toml` / `lake-manifest.json`: ZERO external dependencies (`Init`-only!)
   - Modular Lean files under `DiscreteHodgeExpanders/` + root `DiscreteHodgeExpanders.lean` + `AxiomAudit.lean` + `.gitignore` (ignoring `.lake/`).
   - Keep proofs fast and modular (`lake build --wfail` exit 0 with 0 warnings; `lake env "$HOME/.local/bin/leanchecker" --fresh -v DiscreteHodgeExpanders` exit 0; `#print axioms` on EVERY public theorem confirming ZERO forbidden axioms, reporting exact public theorem count and axiom-free count into `lean_axioms_receipt.txt` scrubbed of `/home/` paths!).
   - **CRITICAL:** Before sealing `SHA256SUMS`, **DELETE `.lake/` completely** from `deliverable/` (test clean build/leanchecker in `/tmp/v36_clean_$$` and delete `/tmp/v36_clean_$$` afterward!). Confirm `0` `.lake/` artifacts remain in `deliverable/`!
   - `verify_independent.py`: pure Python stdlib exact rational/integer verifier (`fractions.Fraction` / `int` ONLY, **ZERO floats**, **ZERO bare `assert`s** — AST-verified!), passing with byte-identical receipts across all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__` created), PLUS a deterministic mutation suite (`>= 20` altered/corrupted inputs ALL rejected!).
   - `README.md` and `FINDINGS.md`: honest `N0`/`N1` scope accounting, every subtle mathematical boundary or assumption disclosed openly, ZERO internal tracking IDs (`OPUS56*`, `V36`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), ZERO `/home/` paths, ZERO em dashes (`—`), ZERO model/vendor/CLI/agent names.
   - Verify BOTH `README.md` and `FINDINGS.md` pass:
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict
     ```
     with **`0 failure(s), 0 warning(s)`**!
   - Seal `SHA256SUMS` covering EVERY file in `deliverable/` except `SHA256SUMS`, verify `(cd deliverable && sha256sum -c --status SHA256SUMS)` exits 0, confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, or `/home/` paths in `deliverable/`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v36_discrete_hodge_spectral_expanders/OPUS56_V36_REPORT.md` (`<= 65` lines) summarizing exact verification receipts, theorem count, axiom-free count, any brief assumptions you sharpened or corrected, key exact rational numbers, and honest limits.
   - **Do NOT commit, push, or open a PR.** An independent blinded auditor will inspect `deliverable/` first.
- **CPU-only:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, never touch the GPU, never run `pkill -f`, `killall`, or `leanchecker --help`.
