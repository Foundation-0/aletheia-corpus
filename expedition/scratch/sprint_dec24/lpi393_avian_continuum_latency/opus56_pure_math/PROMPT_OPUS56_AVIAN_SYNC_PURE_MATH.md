You are conducting a frontier pure-mathematics and mathematical-physics investigation (100% pure continuum PDEs, symplectic/metriplectic geometry, spectral graph theory, harmonic analysis, potential theory, and Lean 4 formal verification).

Create and write all final artifacts into:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable/`

### Mission: Pure Mathematical Analysis & Exact Operator Mapping of Minimal-Latency Collective Synchronization in Continuum & Discrete Formations

Analyze, formalize in Lean 4, and verify with exact rational arithmetic (`fractions.Fraction` / `int`) the complete pure-mathematical structure of how spatially extended ensembles of autonomous agents (modelled on avian flocks and V-formations) maintain collective orientational and phase coherence with minimal propagation latency.

Strip every biological metaphor down to exact mathematical objects (manifolds, PDEs, Lie algebras, brackets, graph spectra, integral kernels, stability inequalities, and sharp obstructions), peel every assumption to certified mathematical bedrock (applying a rigorous false-bedrock sieve: never stop at descriptive naming, empirical fits, or unproved heuristics), and produce a clean **Exact Operator Map (`PURE_MATH_OPERATOR_MAP.md`)** specifying every operator signature, conservation law, dispersion relation, stability threshold, and impossibility obstruction so downstream systems engineers can apply the mathematics cleanly without ambiguity.

### Five Exact Mathematical Pillars to Derive, Prove & Map

#### Pillar 1: Inertial Spin Dynamics (ISM), Second Sound, and Exact Metriplectic (GENERIC) Structure
- Formalize both the continuum PDE on $(\mathbf{v}, \mathbf{s}) \in T S^2$ ($\|\mathbf{v}\|=1, \mathbf{s}\cdot\mathbf{v}=0$):
  $$\partial_t \mathbf{v} = \frac{1}{\chi}\mathbf{s}\times\mathbf{v}, \qquad \partial_t \mathbf{s} = \mathbf{v}\times (J\nabla^2 \mathbf{v}) - \frac{\eta}{\chi}\mathbf{s}$$
  and the discrete graph-Laplacian system on any finite undirected weighted graph $G = (V, E, W)$:
  $$\dot{\mathbf{v}}_i = \frac{1}{\chi}\mathbf{s}_i\times\mathbf{v}_i, \qquad \dot{\mathbf{s}}_i = \mathbf{v}_i\times \Big(J\sum_{j} W_{ij}\mathbf{v}_j\Big) - \frac{\eta}{\chi}\mathbf{s}_i.$$
- Prove exact invariants: $\|\mathbf{v}_i(t)\|^2 = \text{const}$, $\mathbf{s}_i\cdot\mathbf{v}_i = 0$ preserved identically, and total Hamiltonian $H = \frac{1}{2\chi}\sum_i \|\mathbf{s}_i\|^2 + \frac{J}{2}\sum_{(i,j)} W_{ij}(1 - \mathbf{v}_i\cdot\mathbf{v}_j)$ satisfies exact dissipation $\frac{dH}{dt} = -\frac{\eta}{\chi^2}\sum_i \|\mathbf{s}_i\|^2 \le 0$.
- Establish the **exact metriplectic / GENERIC decomposition** (reversible antisymmetric Lie-Poisson bracket on $\mathfrak{so}(3)^N$ generating conservative spin transport + symmetric positive-semidefinite friction operator $M$ acting purely in the $\mathbf{s}$-fiber, verifying exact degeneracy conditions $M\nabla E_{\text{kin+ex}} = \dots$ / reversible vs dissipative split!). Note the exact relation to our verified Axiom-Deletion physics theorem (if helpful, purely as a mathematical identity: pure gradient/dissipative dynamics $M\ge 0$ CANNOT generate rotational/wave transport $\mathbf{v}\times\mathbf{b} = -M H \mathbf{v} \implies \mathbf{b}=0$, proving **mathematically** why an inertial/skew generator is strictly necessary for $O(L)$ ballistic wave propagation!).
- Derive the exact linearized telegrapher / damped-wave equation for transverse phase $\theta(\mathbf{x}, t)$:
  $$\chi\,\partial_{tt}\theta + \eta\,\partial_t\theta - J\nabla^2\theta = 0$$
  and exact eigenmode dispersion on any graph with Laplacian eigenvalues $0 = \lambda_0 \le \lambda_1 \le \dots \le \lambda_{N-1}$:
  $$\omega_{\pm}(\lambda_m) = -i\frac{\eta}{2\chi} \pm \sqrt{\frac{J}{\chi}\lambda_m - \left(\frac{\eta}{2\chi}\right)^2}.$$
- Prove exact **ballistic-to-diffusive crossover**:
  - Critical eigenvalue $\lambda_c = \frac{\eta^2}{4 J\chi}$ and critical spatial diameter $L_c = \frac{2\pi\sqrt{J\chi}}{\eta}$ (or $2\sqrt{J\chi}/\eta$ per convention — state exact normalization explicitly!).
  - Underdamped wave speed $c_s = \sqrt{J/\chi}$, $O(L)$ ballistic transit time $T_{\text{ball}} = L/c_s$ for $L < L_c$ vs overdamped diffusive ($\chi \to 0$) transit time $T_{\text{diff}} = \frac{\eta}{J} L^2$.
  - **Discrete Symplectic / Störmer-Verlet CFL Stability Theorem:** For discrete-time leapfrog integration of the linearized damped wave on graph Laplacian $\mathcal{L}$, prove the exact necessary & sufficient spectral stability region in $(\Delta t, \lambda_{\max}, J/\chi, \eta/\chi)$ (reducing at $\eta=0$ to the exact sharp bound $0 \le \Delta t^2 (J/\chi)\lambda_{\max} \le 4$ where all characteristic roots satisfy $|\mu| = 1$).
  - **Finite-Delay Hopf Instability Wall:** For delayed alignment feedback $\chi\ddot{\theta}(t) + \eta\dot{\theta}(t) + J\lambda\,\theta(t-\tau) = 0$, derive the exact closed-form critical delay $\tau_{\text{crit}}(\lambda, J, \chi, \eta)$ where a conjugate pair crosses the imaginary axis $\operatorname{Re}(s)=0$, proving that zero-damping inertia ($\eta = 0$) is unconditionally unstable for EVERY $\tau > 0$!

#### Pillar 2: Exact Damped-Wave Green's Function & Conformal Loxodromic Semigroup Identity
- Solve the 1D and 3D time-harmonic damped-wave (telegrapher-Helmholtz) equation:
  $$-\nabla^2 G + \gamma^2 G = \delta(\mathbf{x}), \qquad \gamma = \kappa - i k = \sqrt{\frac{-\chi\omega^2 - i\eta\omega}{J}}, \quad \kappa > 0.$$
- Prove the **exact algebraic identity**:
  - In 1D, the spatial propagator is $G_{1D}(x;\omega) = \frac{1}{2\gamma} e^{-\gamma |x|} = \frac{1}{2\gamma} e^{(-\kappa + ik)|x|}$, which IS **algebraically identical** to the one-parameter **linear conformal loxodromic semigroup** $m \mapsto e^{m(\alpha + i\theta)} \in \mathbb{C}^\times \subset \mathrm{PSL}(2,\mathbb{C})$ with radial rate $\alpha = -\kappa < 0$ and twist $\theta = k$!
  - Prove exact composition/factorization on causal half-lines ($x \ge y \ge z \implies G_{1D}(x-z) / G_{1D}(0) = [G_{1D}(x-y)/G_{1D}(0)]\cdot[G_{1D}(y-z)/G_{1D}(0)]$, the exact rank-1 semiseparable / Markovian transfer property!).
  - **Exact Higher-Dimensional & Inner-Product Obstructions:** Prove BOTH:
    1. In $d \ge 2$ (e.g., 3D $G_{3D}(r) = \frac{1}{4\pi r} e^{(-\kappa+ik)r}$), the geometric spreading prefactor $r^{-(d-1)/2}$ BREAKS exact scalar rank-1 semigroup factorization (requiring spherical-harmonic / multipole expansion instead — linking directly to Pillar 4!).
    2. For ANY nontrivial loxodromic element $|\lambda| = e^\alpha \ne 1$ in $\mathrm{GL}(2,\mathbb{C})$ / $\mathrm{PSL}(2,\mathbb{C})$, NO positive-definite Hermitian inner product on $\mathbb{C}^2$ is preserved (exact unitary obstruction: preservation forces $|\lambda| = 1$, collapsing back to the pure elliptic $SO(2)/U(1)$ circle!). Contrast with the exact **Lorentzian / Minkowski $\mathrm{SO}^+(1,3)$ Hermitian determinant invariant** $\det(A X A^\dagger) = \det(X)$ for $A \in \mathrm{SL}(2,\mathbb{C})$.

#### Pillar 3: Topological Fixed-$k$ Adjacency vs Metric Radius — Homothety Invariance & Directedness Obstruction
- Prove **exact homothety invariance**: For any finite point configuration $X \subset \mathbb{R}^d$ in general distance position and any positive scaling $\alpha > 0$ (plus any Euclidean isometry $R\in O(d), t\in\mathbb{R}^d$), the directed $k$-nearest-neighbor graph $G_k(\alpha R X + t)$ is **strictly identical** to $G_k(X)$, hence its normalized graph Laplacian spectrum and Cheeger expansion are 100% invariant under density rescaling!
- Prove **explicit metric-radius collapse counterexample**: For any fixed metric radius $r > 0$ and any finite set $X$ of diameter $>0$, there exists $\alpha_{\text{disc}} > 0$ such that the $\epsilon$-ball graph $G^{\text{met}}_r(\alpha X)$ has zero edges ($\lambda_2 = 0$, complete disconnectivity) AND $\alpha_{\text{comp}} > 0$ such that $G^{\text{met}}_r(\alpha X)$ is the complete graph $K_N$ ($\Theta(N^2)$ edge blowup).
- Prove the **Directed $k$-NN Reciprocity Obstruction**: Give an exact minimal finite point configuration (in $\mathbb{R}^1$ or $\mathbb{R}^2$) where $G_k(X)$ is strictly asymmetric ($j \in \mathcal{N}_k(i)$ yet $i \notin \mathcal{N}_k(j)$), breaking Laplacian self-adjointness and exact momentum conservation $\sum_i \dot{\mathbf{s}}_i = 0$! Characterize exact symmetric restorations (mutual-$k$ vs union-$k$ symmetrization, proving mutual-$k$ can disconnect while union-$k$ preserves weak-to-strong connectivity and restores exact total-spin conservation $\sum_i \dot{\mathbf{s}}_i = 0$!).

#### Pillar 4: Projective Solid-Angle Boundary Integral & Near-Field + Multipole Decomposition
- Formalize the 2D retinal / angular projection operator on $S^2$ around agent $i$:
  $$\mathcal{P}_i[\rho](\hat{\mathbf{u}}) = \int_0^\infty \rho(\mathbf{x}_i + r\hat{\mathbf{u}}) \, w(r)\,dr \quad \text{or solid-angle silhouette integral } \Omega_i(\hat{\mathbf{u}}).$$
- Prove the exact **Near-Field + Far-Field Multipole Error Theorem** for $1/r$ / Yukawa / solid-angle interaction kernels: decomposing interactions into $k$ local topological neighbors + order-$p$ spherical multipole expansion over well-separated clusters (separation ratio $\rho = a/R < 1$) yields an exact certified truncation error bound $C \cdot \rho^{p+1}/(1-\rho)$ with $O(N(k + (p+1)^2))$ total arithmetic operations vs $\Theta(N^2)$ pairwise evaluation!

#### Pillar 5: Spatial-Phase Wavefront Synchronization ($\Delta\phi = 2\pi\Delta x/\lambda$) & Barrier-Free Scheduling Bound
- Formalize coupled phase oscillators / wake-aligned formations along spatial offsets $x_0 < x_1 < \dots < x_{m-1}$ where trailing oscillator $i$ tracks the spatially retarded phase $\phi_i^*(t) = \phi_{i-1}(t) - \frac{2\pi}{\lambda}(x_i - x_{i-1})$.
- Prove exact phase-locking existence & stability threshold (Kuramoto / phase-lagged chain condition $|\Delta\omega_{\text{detune}}| < K$ for stable locking, exact phase-slip obstruction when $|\Delta\omega| > K$) AND prove the exact **Wavefront vs Global-Barrier Latency Theorem**: for a pipeline/formation of $M$ stages with per-stage step latencies $\{T_1,\dots,T_M\}$ subject to bounded jitter $T_i \in [T_{\min}, T_{\max}]$, global barrier synchronization pays $K \cdot \max_i T_i$ per $K$ waves (strictly dominated by the worst-case tail across all $M$ stages), whereas phase-locked wavefront pipelining achieves steady-state throughput governed by the stage-local bottleneck with exact amortized latency gap proven cleanly over $\mathbb{Q}$!

### Formal Verification in Lean 4 (`deliverable/lean/AvianSyncPureMath.lean`)
- Build a clean, self-contained Lean 4 file (zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`; check axiom footprint via `#print axioms` on EVERY headline theorem — aim for at most `{propext, Quot.sound}` or standard axioms with ZERO `sorryAx` or custom axioms!).
- Verify with `lake build` AND `$HOME/.local/bin/leanchecker --fresh` (exit 0) AND record full `#print axioms` audit in `lean_replay.txt`!
- Formally prove theorems spanning ALL FIVE PILLARS (target 40+ crisp, non-vacuous theorems covering: ISM norm & orthogonality preservation, Hamiltonian dissipation $\frac{dH}{dt} \le 0$, pure-dissipative rotational impossibility, exact telegrapher discriminant & $O(L)$ vs $O(L^2)$ crossover, discrete leapfrog CFL $|\mu|=1 \iff 0 \le \Delta t^2\omega^2 \le 4$, 1D damped-wave semigroup = linear loxodromic identity + positive-definite inner-product obstruction for $|\lambda|\ne 1$ + $\mathrm{SL}(2,\mathbb{C})$ Hermitian determinant invariance, topological $k$-NN homothety invariance + metric-radius collapse counterexample + asymmetric $k$-NN spin-conservation failure & union-$k$ restoration, multipole geometric truncation bound $\sum_{n>p} \rho^n = \rho^{p+1}/(1-\rho)$, and wavefront vs global-barrier latency separation!).

### Exact Rational Oracle & Tamper Controls (`deliverable/verify_avian_sync_math.py`)
- Pure `fractions.Fraction` / `int` exact verification of all finite algebraic identities, discrete graph ISM/symplectic trajectories, asymmetric $k$-NN counterexample, metric-collapse counterexample, delayed-feedback instability witnesses, multipole bounds, and wavefront-vs-barrier bounds.
- Include at least **18 explicit tampered negative controls** (each violating a specific hypothesis: e.g., CFL violation $\Delta t^2\omega^2 > 4$, asymmetric $k$-NN breaking total spin conservation, metric dilation breaking $\lambda_2 > 0$, $\eta=0$ with $\tau > 0$ delay instability, $|\lambda|\ne 1$ breaking positive-definite norm, detuning $|\Delta\omega| > K$ breaking phase-lock) and verify 100% of tampered controls are rejected for their exact pre-named obstruction!
- ZERO bare `assert` statements; verified byte-identical across all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

### Deliverable Requirements (Audit-Ready, Pure Math, Public-Safe!)
Write into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable/`:
- `FINDINGS.md` (`<= 30` lines executive summary: exact theorems, Lean theorem counts, axiom footprint, exact equations, falsifiers, Law-4 novelty `N0/N1/N2`)
- `PURE_MATH_OPERATOR_MAP.md` (crisp, self-contained **Operator Specification & Transfer Map** designed so an independent systems/algorithm designer can read ONLY this map + the Lean signatures and instantiate every operator cleanly with exact stability thresholds and exact obstructions!)
- `AVIAN_SYNC_PURE_MATH_REPORT.md` (full mathematical monograph + recursive bedrock analysis; ZERO em-dashes U+2014, ZERO `/home/` paths, ZERO internal IDs like `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, ZERO ML/AI jargon — 100% pure mathematical physics, passing `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`)
- `README.md` (clean study overview passing `verify_apros_gate.py --dupes --strict`)
- `lean/AvianSyncPureMath.lean` + `lean/lakefile.lean` + `lean/lean-toolchain` + `lean/check.sh` + `lean_replay.txt`
- `verify_avian_sync_math.py` + `receipt.json`
- `SHA256SUMS` (covering every file in `deliverable/`, verified `sha256sum -c SHA256SUMS` exit 0!)

Cap threads (`OMP_NUM_THREADS=4`). Verify `SHA256SUMS`, `lake build`, `leanchecker --fresh`, `#print axioms`, 3-mode Python parity, 0 bare asserts, and `verify_apros_gate.py --dupes --strict` before finishing cleanly!
