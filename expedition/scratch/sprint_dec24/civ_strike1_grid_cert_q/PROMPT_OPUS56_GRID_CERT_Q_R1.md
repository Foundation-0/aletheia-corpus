You are a frontier applied mathematician and control-systems verification researcher working on a high-impact civilization-scale engineering bottleneck (`CUDA_VISIBLE_DEVICES=""`).

### Problem: Exact-Rational Stability & Cascading-Fault Certification for Low-Inertia Renewable Power Grids (`Grid-Cert-Q`)
One of the largest real-world engineering obstacles to transitioning electric grids to 100% solar, wind, and battery storage is **transient stability and cascading frequency/angle collapse in low-inertia inverter-dominated grids** (Grid-Forming inverters [GFM] with droop / Virtual Synchronous Machine [VSM] controls coupled to synchronous generators across nonlinear AC transmission networks).

Today, grid operators rely on floating-point numerical time-domain simulations and linearized small-signal eigenvalue checks. Both have catastrophic blind spots:
- Linearized checks miss **nonlinear separatrix crossings and transient fault-ride-through collapse** (giving false confidence right before a blackout!).
- Floating-point simulations cannot **prove** that an entire operating envelope of fault durations, renewable generation mixes, and load perturbations stays inside the Region of Attraction (RoA) and frequency-nadir safety corridor (`|\Delta f| <= f_{\max}`, voltage/angle margins).

### Your Mission (Round 1 — to be adversarially peer-reviewed and extended in Round 2!)
Build a self-contained, formally grounded, exact-rational (`fractions.Fraction`) mathematical theory, constructive controller-design theorem, AND executable machine-checkable certificate engine under:
`$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike1_grid_cert_q/deliverable/`

Concretely:
1. **Exact Nonlinear Physical Model (Standard Power-Systems Formulation — Zero Toy Shortcuts!):**
   - Model coupled multi-bus nonlinear swing / GFM-VSM dynamics:
     $$M_i \ddot{\delta}_i + D_i \dot{\delta}_i = P_i - \sum_{j \neq i} B_{ij} \sin(\delta_i - \delta_j) - \text{(optional nonlinear/saturation/GFM droop damping)}$$
   - Cover realistic benchmark topologies:
     - **Single-Machine Infinite Bus (SMIB)** with exact nonlinear fault-on / post-fault critical clearing time (CCT) certification;
     - **3-bus / 4-bus / IEEE 9-bus reduced Kron-network** low-inertia mixed synchronous + GFM-inverter grid under 3-phase short-circuit fault & line-trip contingencies!
2. **Exact-Rational Rigorous Enclosure of Nonlinear $\sin(\theta), \cos(\theta)$ & Energy/Lyapunov Functions:**
   - Using ONLY exact rational arithmetic (`fractions.Fraction`, `int`, ZERO floating-point in the certificate checker!), construct provably sound polynomial/Taylor remainder bounds on $\sin(\theta)$ and $\cos(\theta)$ over arbitrary rational intervals, yielding:
     - Exact-rational **Energy-Function / Lyapunov Basin-of-Attraction Certificates** ($V(\delta, \omega) < V_{\mathrm{crit}}$ and $\dot{V} \le 0$ strictly inside the safe region, certifying guaranteed asymptotic return to synchronization!);
     - Exact-rational **Validated ODE Flow-Pipe / Barrier Enclosures** during the fault-on interval $[0, t_{\mathrm{cl}}]$ (Picard-Lindelof / Lohner / exact rational Taylor-model interval+affine enclosures) that **formally certify a lower bound on Critical Clearing Time ($t_{\mathrm{cl}}^{\mathrm{cert}}$)** AND **strict frequency-nadir safety** ($|\omega_i(t)| \le \omega_{\max}$ for all $t \ge 0$)!
3. **Genuine Engineering Breakthrough — Exposing Linearized Blind Spots + Provable GFM Controller Improvement:**
   - **Linearization Falsifier:** Construct an explicit, physically realistic low-inertia high-IBR parameter regime that PASSES standard small-signal linearized eigenvalue stability (all eigenvalues strictly in left half-plane with healthy damping ratio!) yet **FAILS nonlinear fault ride-through** (provably escapes the separatrix under a realistic short fault, witnessed by a verified exact-rational escape trajectory!).
   - **Constructive GFM-VSM Energy-Shaping Redesign:** Derive and formally prove a clean **nonlinear damping / adaptive virtual-inertia / angle-aware power-limiting law** for GFM inverters (implementable in standard digital inverter firmware!) that **provably expands the certified Critical Clearing Time ($t_{\mathrm{cl}}^{\mathrm{cert}}$) and certified RoA volume** on the exact same hardware power ceiling (respecting inverter current/power saturation limits $|P_{\mathrm{inv}}| \le P_{\max}$ — NEVER cheat with unbounded power!!).
   - Quantify the exact certified improvement factor (e.g., certified CCT gain, certified renewable penetration headroom gain before loss of stability) across SMIB + multi-bus low-inertia benchmarks!
4. **Zero-Shared-Code Independent Verification & Falsification Controls:**
   - Build `grid_cert_engine.py` (certificate synthesizer & controller comparison) and a **strictly zero-shared-code** `check_grid_certificate.py` (imports ONLY Python stdlib `fractions`, `json`, `math`, `hashlib`, `sys` — ZERO imports from `grid_cert_engine.py`!) that independently re-verifies every rational inequality, Taylor remainder bound, Picard inclusion, Lyapunov decrease, power-saturation constraint, and falsifier escape witness!
   - Include **adversarial false controls** (e.g., fault duration exceeding true CCT, weakened damping, violated saturation cap) and prove that `check_grid_certificate.py` REJECTS every single false claim!
   - Include mutation tests killing every soundness-critical sign/bound mutant (`0` excused mutants).
   - Run `3x R4` parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256, ZERO bare `assert`s!).
   - Generate sorted `SHA256SUMS` covering all deliverable files (`sha256sum -c` 100% OK).

### Deliverables inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike1_grid_cert_q/deliverable/`
- `grid_cert_engine.py`, `check_grid_certificate.py`, `run_grid_benchmarks.py`, `certificates/*.json`, `THEOREMS.md`, `README.md`, `SHA256SUMS`, and `FINDINGS.md` (`<= 38` lines: exact certified CCT gains across SMIB & multi-bus grids, linearized blind-spot counterexample, saturation-respecting GFM controller theorem, false-control refutation counts, mutation kill counts, `3x R4` SHA-256, and honest scope limits / open questions for Round 2 peer review!).
- ZERO internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`), ZERO `/home/` paths, ZERO em-dashes in docs!
