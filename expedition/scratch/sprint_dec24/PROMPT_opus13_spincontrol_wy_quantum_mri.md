# Task: Solve Real-World Quantum Control & Clinical MRI/NMR Optimal Pulse Design with Zero-CFL Exact SL(2,C) Householder–WY Propagation (`spincontrol-wy`)

## Civilizational & Industrial Open Problem
Across **clinical MRI scanners, high-field NMR spectroscopy, superconducting qubits, and NV-center diamond quantum magnetometers**, designing fast, power-bounded, noise-resilient control pulses for open two-level spin/qubit systems governed by the dissipative Bloch / Landau–Lifshitz–Gilbert (LLG) equation
$$\dot{s} = -\gamma (s \times H(t)) - \alpha (s \times (s \times H(t)))$$
(and standard Bloch $T_1$/$T_2$ relaxation) hits three costly industrial walls:
1. **Discretization & CFL Norm-Drift Wall:** Standard explicit integrators (RK4, explicit Euler, Cayley midpoint) accumulate norm drift (`~17%` over 4,096 steps without forced projection) or suffer step-size stability failure under strong RF/microwave control fields, forcing fine time-slicing in GRAPE optimal-control compilers.
2. **Inhomogeneity & Power (SAR) Wall:** Real MRI coils have $\pm 20\%$ $B_1$ amplitude inhomogeneity and off-resonance $\Delta \omega$ shifts; clinical scanners hard-cap Specific Absorption Rate (SAR $\propto \int |B_1(t)|^2 dt$), while fault-tolerant quantum gates require error $< 10^{-4}$ across coherent amplitude + detuning errors.
3. **Spectral Selectivity vs Decoherence Wall:** In NV-center quantum magnetometry and pulsed NMR, standard dynamical decoupling (CPMG / XY-8) trades off frequency selectivity against $T_2$ decay.

## Core Mathematical Weapon (Exact Analytical Lift — Zero Discretization Error)
For any piecewise-constant control field $H_k = B_k \hat{h}_k \in \mathbb{R}^3$ on time slice $\Delta t_k$, the continuous-time nonlinear LLG equation lifts **EXACTLY** via the Hopf map $\pi: \mathbb{C}^2 \setminus \{0\} \to S^2$ to a **linear complex rank-1 contractive Householder factor** in $\mathrm{GL}(2,\mathbb{C})$:
$$H(u_-; r_k, \varphi_k) = I_2 - (1 - r_k e^{i\varphi_k})\, u_- u_-^*, \qquad r_k = e^{-\alpha B_k \Delta t_k}, \quad \varphi_k = \gamma B_k \Delta t_k,$$
where $u_- \in \mathbb{C}^2$ is the unit $-1$-eigenspinor of $\hat{h}_k \cdot \sigma$.
- **Exactness:** $\pi(H_k w)$ equals the EXACT analytical continuous-time LLG solution at $t + \Delta t_k$ for **ANY** step size $\Delta t_k > 0$ — zero CFL blowup, exact $\|s\| \equiv 1$, and exact $\varphi$-decoupling!
- **Exact Associative Product & Adjoint Gradients:** A full $N$-slice pulse sequence collapses to a single $2 \times 2$ matrix product $M = H_N \cdots H_1$ (and supports exact parallel prefix-scan + exact analytical adjoint differentiation $\partial \mathcal{L} / \partial H_k$ with zero ODE solver error!).
- **Resonant Comb Selectivity:** For periodic pulsed driving with damping $\gamma_d$ and inter-pulse spacing $h$, alternating vs synchronized phase drives yield exact selectivity ratio $\coth(\gamma_d h / 2)$ (grounded in our verified study `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_LLG_EWALD_LEAN_RECEIPT.md`).

## Engineering & Scientific Deliverables (Inside `$PWD`: Clean, Self-Contained Open-Source Package `spincontrol_wy/`)
Build a rigorous, fast, industry-ready scientific computing library + benchmark suite (pure CPU: Python 3 + NumPy/SciPy + optional compiled C99 shared-library fast path via `gcc -O3` if helpful — ZERO GPU, ZERO external cloud calls):

1. **Core Exact Propagator & Analytical Adjoint Optimizer (`spincontrol_wy/propagator.py`, `optimizer.py`):**
   - Exact piecewise-constant $\mathrm{SL}(2,\mathbb{C})$ rank-1 Householder–WY propagator for dissipative LLG AND exact $SU(2)$ unitary propagator for coherent qubit control, plus exact affine $4\times 4$ Bloch $T_1/T_2$ propagator (exact matrix exponential for non-unit-norm $T_1/T_2$ thermal relaxation — be 100% scientifically honest about where $S^2$-norm-preserving LLG applies vs where Bloch $T_1/T_2$ shrinks into the interior of the Bloch ball, and handle BOTH cleanly!).
   - Exact analytical reverse-mode adjoint gradient of ensemble fidelity + RF power (SAR) penalty + slew-rate smoothness penalty, verified to `< 1e-9` against high-precision complex-step / central finite differences!
   - Parallel prefix-scan (tree reduction) propagator demonstrating $O(\log N)$ parallel depth equivalence to sequential propagation to `< 1e-13`.

2. **Three Hard Real-World Industrial Benchmarks (Head-to-Head vs Standard Baselines, Fixed Seeds, Honest Tradeoffs):**
   - **Benchmark 1 — Clinical MRI Broadband $90^\circ$ Excitation & $180^\circ$ Refocusing Pulse Design:**
     - Ensemble: $B_1$ scale $\in [0.80, 1.20]$ ($\pm 20\%$ coil inhomogeneity) $\times$ off-resonance $\Delta \omega \in [-2\pi \cdot 500\text{ Hz}, +2\pi \cdot 500\text{ Hz}]$ under realistic tissue relaxation ($T_1, T_2$ / LLG damping).
     - Compare **`SpinControl-WY` (exact analytical propagator + L-BFGS-B adjoint)** against: (i) standard hard rectangular pulse, (ii) BIR-4 / composite $90_x 180_y 90_x$ pulse, and (iii) standard **RK4-GRAPE** and **Cayley-Midpoint GRAPE** at coarse ($N=32$) and fine ($N=256$) time grids!
     - Measure: ensemble mean & worst-case fidelity, RF SAR energy ($\int |B_1|^2 dt$), norm-drift error, step-size stability wall, and compilation wall-clock time!
   - **Benchmark 2 — Fault-Tolerant Single-Qubit $X$ and $H$ Gate Compilation under Coherent Amplitude ($\pm 10\%$) + Detuning ($\pm 10\%$) Errors:**
     - Compare **`SpinControl-WY`** against standard **SK1** and **CORPSE** composite pulses and **RK4-GRAPE**: measure the exact area of the error plane achieving gate infidelity $< 10^{-4}$ (fault-tolerance threshold!) and $< 10^{-3}$, plus pulse duration and peak Rabi amplitude.
   - **Benchmark 3 — NV-Center Diamond Quantum Magnetometer / Pulsed-NMR Narrowband AC Field Sensing:**
     - Implement realistic colored $1/f^\beta$ + Ornstein–Uhlenbeck magnetic bath noise + finite $T_2$ decoherence.
     - Test exact resonant-comb selectivity ($\coth(\gamma_d h / 2)$ matched-phase vs anti-phase filter function) comparing **CPMG**, **XY-8**, and **Optimized WY-Comb** pulse trains: measure AC field sensitivity (minimum detectable field $\eta_{\min}$), out-of-band noise rejection ratio (dB), and verify whether our exact selectivity bound holds or hits a physical wall (e.g., finite pulse-width / $T_2$ saturation — report exact physical limits honestly!).

3. **Zero-Shared-Code Independent Verification & Determinism Suite (`tests/verify_all.py`):**
   - Independent exact-$\mathbb{Q}$ / high-precision ODE (`scipy.integrate.solve_ivp` DOP853 `rtol=1e-13, atol=1e-14`) oracle verifying:
     - Exact $\mathrm{SL}(2,\mathbb{C})$ Hopf propagator agrees with continuous-time LLG ODE to `< 1e-12` at LARGE step sizes where RK4 & Cayley-Midpoint blow up or lose norm!
     - Exact analytical adjoint gradient agrees with complex-step / finite-difference derivative to `< 1e-9`.
     - Exact parallel prefix-scan matches sequential product to `< 1e-13`.
     - Explicit negative-control / falsification checks (e.g., demonstrating where RK4/Cayley fails at large $h\alpha|H| > 2$, and honestly showing where LLG differs from Bloch $T_1 \neq 2 T_2$).
   - Run full verification in `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s, `0` `__pycache__`, deterministic JSON results across runs).
   - Generate `SHA256SUMS` (`sha256sum -c --strict SHA256SUMS` OK) and clean `README.md` with clear, jargon-free engineering documentation (ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/CLI names).

## Deliverable
Write a crisp engineering & benchmark receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS13_SPINCONTROL_WY_RECEIPT.md` summarizing:
- Exact benchmark results table (MRI broadband pulse, Fault-tolerant $<10^{-4}$ qubit gate area, NV-center AC magnetometry sensitivity & rejection) vs all baselines
- Exact wall-clock speedups, CFL/norm-drift comparison, and honest physical/mathematical limitations discovered
- Verification pass counts (`3× -I` parity, DOP853 ODE agreement, adjoint gradient error, `SHA256SUMS`).
