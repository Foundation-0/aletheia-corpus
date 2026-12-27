You are conducting a frontier mathematical-physics, formal-verification, and compute/inference systems investigation for **LPI-393**:
> *"continuum why peel how groups of avians maintain formation with minimal latency and how the same fundamentals can be applied to compute & inference"*

Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/` and write all final artifacts into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/deliverable/`.

### First-Step Context Checks
1. Read `interpose.json` in your current working directory (the SOP-19 domain-stripped interposition hits against our local expedition corpus).
2. Also check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/PRIOR_ART_LOXO_REL.md` if present (a parallel scout is recording primary avian physics references alongside Topic A).
3. You are on a CPU-only worker (`CUDA_VISIBLE_DEVICES=""`). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for NumPy/SciPy/PyTorch experiments and `$HOME/.local/bin/leanchecker` + Lean 4 (`lake`) for formal proofs. Cap threads (`OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`, `torch.set_num_threads(4)`).

### Core Mandate — Strict Law 5 (ZERO Biomimicry Poetry!) + Full SOP-27 Continuum Why-Peel
Every single claim from avian flocking / V-formation physics MUST be stripped of biological labels (Stage A -> Stage B) down to exact continuum PDEs, discrete graph/spectral operators, conservation laws, dispersion relations, and error bounds, then peeled recursively via **SOP-27** (with explicit T1–T4 false-bedrock sieve) down to certified mathematical bedrock, AND transferred to **compute & inference** ONLY via exact typed operators with falsifiable kill gates and matched-FLOP benchmarks!

Peel ALL FOUR physical minimal-latency mechanisms and check their unification/obstructions:

#### Mechanism M1: Inertial Spin Model (ISM) Second-Sound Turn Waves vs Overdamped Diffusive Lag
- Raw continuum dynamics (Cavagna et al. ISM on unit velocity sphere $\mathbf{v}(\mathbf{x},t) \in S^2$ coupled to internal spin generator $\mathbf{s}(\mathbf{x},t) \in T_{\mathbf{v}} S^2$, $\mathbf{s}\cdot\mathbf{v}=0$):
  $$\partial_t \mathbf{v} = \frac{1}{\chi}\mathbf{s}\times\mathbf{v}, \qquad \partial_t \mathbf{s} = \mathbf{v}\times (J\nabla^2 \mathbf{v}) - \frac{\eta}{\chi}\mathbf{s}$$
  (and discrete graph Laplacian form $\dot{\mathbf{v}}_i = \frac{1}{\chi}\mathbf{s}_i\times\mathbf{v}_i$, $\dot{\mathbf{s}}_i = \mathbf{v}_i\times J\sum_{j\in\mathcal{N}(i)}\mathbf{v}_j - \frac{\eta}{\chi}\mathbf{s}_i$).
- Derive & prove exact linear dispersion relation for transverse phase/orientation perturbations:
  $$\omega^2 + i\frac{\eta}{\chi}\omega - \frac{J}{\chi} k^2 = 0 \implies \omega_{\pm}(k) = -i\frac{\eta}{2\chi} \pm \sqrt{\frac{J}{\chi}k^2 - \left(\frac{\eta}{2\chi}\right)^2}$$
- Derive the exact **ballistic-to-diffusive crossover length** $L_c = \frac{2\sqrt{J\chi}}{\eta}$ (or $k_c = \frac{\eta}{2\sqrt{J\chi}}$), sound speed $c_s = \sqrt{J/\chi}$, and exact scaling law:
  - Overdamped / first-order Vicsek diffusion ($\chi \to 0$): latency scales as $T_{\text{diff}}(L) \sim \frac{\eta}{J} L^2$ (quadratic bottleneck!).
  - Underdamped / conserved-spin second sound ($L < L_c$): latency scales as $T_{\text{ball}}(L) \sim \frac{L}{c_s} = L\sqrt{\chi/J}$ (linear speed-of-sound propagation with constant wave velocity and minimal waveform distortion!).
- **Delay-Hopf Obstruction:** Include finite sensor/communication latency $\tau > 0$ and derive the exact stability wall $\tau_{\text{crit}}$ where inertial phase lead overshoots into self-sustained oscillation!
- **Exact Cross-Domain Isomorphism:** Show the exact mathematical equivalence between ISM and **GENERIC / Landau-Lifshitz-Gilbert (LLG) metriplectic spinor dynamics** (reversible symplectic Poisson bracket $L\nabla H$ generating conservative $S^2$ wave transport + irreversible dissipative bracket $M\nabla S$ giving damping $\eta/\chi$ — zero poetry, exact bracket identities!).
- **Compute & Inference Transfer (M1 -> Symplectic Second-Sound Depth/Token Propagation):**
  - Standard deep residual networks / standard message-passing GNNs / naive looped transformers / Jacobi iterative decoders execute **overdamped first-order diffusion** $h^{t+1} = h^t + \Delta t \, \mathcal{L}(h^t)$ — causing oversmoothing and $O(L^2)$ information propagation latency across graph diameter or layer depth!
  - Replace with a **Conserved-Momentum / Symplectic Second-Sound Propagator** (discrete leapfrog / Störmer-Verlet or exact $S^2$-norm-preserving spin-wave layer) with controllable damping $\eta/\chi$: prove exact $O(L)$ linear propagation speed, exact norm conservation (zero exploding/vanishing norm!), exact stability bound (CFL condition $\Delta t \sqrt{\lambda_{\max}(\mathcal{L}) J/\chi} < 2$), AND exact failure wall when $\eta = 0$ (ringing/reflection) or $\tau > \tau_{\text{crit}}$!

#### Mechanism M2: Topological Fixed-$k$ ($k \approx 6$–$7$) Neighborhood vs Metric Radius Cutoff
- Prove exact spectral-gap / Cheeger-constant invariance of $k$-NN graphs under arbitrary isotropic density/scale rescaling $x \mapsto \alpha x$, vs metric $\epsilon$-ball graphs which suffer catastrophic percolation disconnectivity ($\lambda_2 \to 0$) under dilation and $O(N^2)$ degree blowup under compression!
- Analyze why $k \approx 6$–$7$ sits right above the 3D random-geometric connectivity threshold and balances $\lambda_2$ (mixing / propagation speed) against $O(k)$ per-node compute/bandwidth.
- **Compute & Inference Transfer (M2 -> Scale-Invariant Top-$k$ Sparse Routing & KV/Token Selection):** Compare fixed-threshold metric/dot-product sparse attention vs topological top-$k$ attention under distribution/scale/temperature shifts (and diagnose the exact obstruction: non-symmetric $k$-NN directedness breaking detailed balance / exact spectral reciprocity unless symmetrized!).

#### Mechanism M3: Projective Visual Field (Global $O(1)$ Solid-Angle Integral + Local $k$-NN)
- Formalize Pearce et al.'s retinal projection operator: each bird observes the boundary of the flock via a 2D angular projection (solid-angle silhouette on $S^2$), which is an **$O(1)$ rank-bounded global integral** over far-field agents combined with high-resolution local neighbors.
- Prove exact mathematical equivalence to **Fast Multipole Method (FMM) / Low-Rank Global Projection + Local Sparse Attention** ($O(N(k+r))$ complexity with certified far-field multipole error bound $O((a/R)^{p+1})$ vs $O(N^2)$ full all-to-all attention and vs pure local attention's $O(L)$ hop bottleneck!).

#### Mechanism M4: Aerodynamic Wake Phase-Locking ($\Delta\phi = 2\pi\Delta x/\lambda$)
- Formalize Portugal et al.'s V-formation upwash phase-locking: spatial lag $\Delta x$ determines exact optimal wingbeat phase offset $\Delta\phi = 2\pi\Delta x/\lambda$ so every trailing bird extracts positive upwash without global barrier synchronization!
- **Compute & Inference Transfer (M4 -> Barrier-Free Spatial-Phase Wavefront Scheduling & Exact Braid Check with Bronze Dial):** Formalize wavefront / systolic pipeline & asynchronous KV/prefetch scheduling where stage $i$ fires at exact spatial phase $\phi_i = \phi_0 + \omega \Delta x_i$ eliminating global all-reduce/barrier stalls; prove exact throughput-latency gain AND explicitly test under Law 5 whether this is an exact morphism to or distinct from staggered-wait double-buffered fetch-write schedules!

#### Exact Cross-Thread Braid Check (`LPI-393` x `LPI-392` `loxo-rel`)
- Test strictly under Law 5: Does `loxo-rel` (conformal/loxodromic scale-rotation on $\mathbb{C}/\mathbb{H}^3/S^2$) form an **exact algebraic/geometric braid** with ISM $S^2$ second-sound spin waves + topological $k$-NN + projective global integral (for instance: a single layer that combines $O(L)$ ballistic spin-wave transport or loxodromic damped-wave Green's function $G(\Delta x, \omega) \propto e^{(-\alpha + i k)\Delta x}$ — wait: CHECK THIS! A damped 1D/continuum second-sound Helmholtz Green's function $G(r) = \frac{1}{2\gamma} e^{-\kappa r} e^{i k r} = \frac{1}{2\gamma} e^{(-\kappa + ik)r}$ IS LITERALLY A LOXODROMIC COMPLEX EXPONENTIAL!!), OR is there an obstruction? **TEST THAT HYPOTHESIS RIGOROUSLY — DO NOT HAND-WAVE!** Derive the exact damped-wave Green's function of the telegrapher / ISM linearized PDE in 1D and 3D and verify mathematically whether its spatial propagator IS the exact linear conformal loxodromic kernel $e^{(-\alpha + i\theta)|m-n|}$!

### Formal Verification in Lean 4 (`deliverable/lean/AvianContinuumLatency.lean`)
- Build a clean standalone Lean 4 file (zero `sorry`, zero `axiom`, zero `native_decide`, zero `admit`) passing `lake build` AND `$HOME/.local/bin/leanchecker --fresh` (exit 0)!
- Prove exact theorems covering:
  1. Exact ISM / LLG spin-norm conservation ($\frac{d}{dt}\|\mathbf{v}\|^2 = 0$, orthogonality $\mathbf{s}\cdot\mathbf{v}=0$ preserved by cross-product symplectic generator) and discrete energy / symplectic invariant identities.
  2. Exact telegrapher / ISM dispersion algebraic identity, underdamped vs overdamped discriminant threshold ($4 J \chi k^2 > \eta^2 \iff L < L_c$), and exact $O(L)$ vs $O(L^2)$ latency crossover inequality.
  3. Exact discrete leapfrog / Störmer-Verlet CFL stability bound (characteristic roots lie on the unit circle $|\mu| = 1$ iff $0 \le \Delta t^2 \omega^2 \le 4$!).
  4. Exact damped-wave Green's function / loxodromic kernel identity (exact algebraic identity linking the telegrapher/Helmholtz resolvent kernel $e^{(-\kappa + i k)m}$ to the linear loxodromic semigroup $L_m$ — proving whether M1+`loxo-rel` share the EXACT same bare operator!).
  5. Exact topological $k$-NN scale invariance theorem (isomorphism of $k$-NN adjacency under every strict positive homothety $x \mapsto \alpha x$, $\alpha > 0$, contrasted with an explicit counterexample where metric $\epsilon$-ball loses connectivity!).
  6. Exact spatial-phase wavefront / barrier-free pipeline latency bound vs global-barrier synchronous step latency.

### Controlled CPU Compute & Inference Benchmarks (`deliverable/run_benchmarks.py`)
Run fast, rigorous, multi-seed, matched-FLOP CPU experiments (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES=""`, `torch.set_num_threads(4)`):
1. **Benchmark 1 (Ballistic Second-Sound vs Overdamped Diffusive Propagation in Deep/Looped Neural & Graph Layers):** Matched-parameter, matched-FLOP long-range information propagation over chain/ring/2D-grid graphs and looped-transformer/GNN stacks of diameter $L \in \{16, 32, 64, 128\}$: measure steps-to-signal-arrival, signal-to-noise ratio, gradient/norm preservation, and test accuracy on a long-range boundary-to-interior classification/parity-free routing task across 8 seeds (plus ablation of damping $\eta/\chi$: overdamped vs critically damped vs underdamped second-sound vs undamped ringing failure!).
2. **Benchmark 2 (Topological Top-$k$ vs Metric Threshold Sparse Attention under Scale Shift):** Evaluate attention accuracy, connectivity ($\lambda_2$), and FLOPs across $10\times$ input/temperature scale shifts ($0.1\times \to 10\times$)!
3. **Benchmark 3 (Projective Global Integral + Local $k$-NN vs Pure Local vs Full $O(N^2)$ Attention):** Measure wall-clock latency, FLOPs, and global-consensus + local-detail task accuracy as sequence length scales ($N = 128 \to 2048$)!
4. **Benchmark 4 (Wavefront Phase-Locked Pipeline vs Global Barrier Sync Simulation + Damped-Wave Loxodromic Attention Kernel Test):** Quantify exact latency/throughput gain under heterogeneous worker/layer jitter AND test the exact telegrapher-Green's-function (`loxo-rel`) kernel head-to-head against pure diffusion ($\theta=0$) and pure oscillation ($\alpha=0$)!
- Report exact per-seed metrics + Holm-Bonferroni corrected p-values in `results.json` and report EVERY failure/obstruction mode honestly!

### Deliverable Requirements (Audit-Ready & Public-Safe!)
Write into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/deliverable/`:
- `FINDINGS.md` (`<= 30` lines executive summary with exact claims, verbatim equations, numbers, falsifiers, Law-4 tag, file paths)
- `AVIAN_CONTINUUM_WHY_PEEL_REPORT.md` (complete SOP-27 Why-Peel with T1–T4 false-bedrock sieve, M1–M4 exact continuum math, Law-5 braid proof/obstruction with `loxo-rel`, benchmark tables, compute/inference architectural blueprint; clean external prose: ZERO em-dashes U+2014, ZERO `/home/` paths, ZERO internal IDs like `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, passing `verify_apros_gate.py --dupes --strict`)
- `lean/AvianContinuumLatency.lean` + `lean/lakefile.lean` / `lean/lean-toolchain` (verified with `lake build` AND `$HOME/.local/bin/leanchecker --fresh` exit 0)
- `run_benchmarks.py` and `verify_exact_oracle.py` (ZERO bare `assert` statements; exact 3-mode Python parity `-I -B`, `-I -O -B`, `-I -B -W error`)
- `results.json`
- `SHA256SUMS` (covering every deliverable file, verified with `sha256sum -c SHA256SUMS`)

Verify `SHA256SUMS`, 3-mode Python parity, `leanchecker --fresh`, zero bare asserts, and `verify_apros_gate.py --dupes --strict` before exiting cleanly.
