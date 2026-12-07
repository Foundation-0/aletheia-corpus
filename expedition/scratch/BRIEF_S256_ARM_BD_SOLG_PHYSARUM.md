# Task: Build & Verify Track S256 / EXP-Q123 Arms B & D (Silicon SOLG CMOS Mismatch + Fluid-Surge / Physarum Adaptive Conductance)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
**CRITICAL HYGIENE (`WEIGHTS=0 / ELF=0` inside `expedition/`):**
- Put ALL Python/JSON/Markdown code & reports in `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/`.
- Do NOT touch `arm_a_lean/`, `AUDIT_LOG.md`, `EXPERIMENTATION_QUEUE.md`, `track-s254*`, or `track-s255*`.

## Reference Preregistration
Read `$HOME/Projects/expedition/track-s256-resistance-solg-lean/PREREG_Q123.md` (Arms B & D, locked SHA-256 `79246628e137`) and `$HOME/Projects/expedition/scratch/PI_INSIGHT_FLUID_SURGE_OPT.md`.
If `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_VERDICT.json` exists, read its P5 (`SOLG`/Physarum ns/gate-step) to report silicon-calibrated wall/energy estimates (otherwise note `PENDING_Q124_CALIBRATION` honestly).

## Two Clean, Falsifiable Experimental Engines (100% Zero-Dependency Pure Python `python3 -I -B`)
Write fast, zero-dependency pure Python (`python3 -I -B`, using sparse Conjugate Gradient / Cholesky for graph Laplacians + vectorized-loop RK4 for ODEs so all `3x -I` tests run cleanly under standard `python3 -I -B` with zero third-party packages).

### 1. Arm B (`solg_sim.py`): Silicon Bidirectional Self-Organizing Logic Gates (`SOLG`) & CMOS Mismatch Cliff
- Implement a clean-room Traversa-Di Ventra-style continuous-time ODE solver (RK4 / adaptive damped MemComputing / SOLG dynamical system with voltage variables `v_i in [-1, 1]` and short/long-term clause memory variables `x_s, x_l`) for bounded **3-SAT** clauses:
  - Test across `N in {10, 20, 30}` variables at hard phase-transition ratio `alpha = 4.26` (`M = round(4.26 * N)` clauses), `20` deterministic planted-SAT instances per `N`, PLUS `10` guaranteed **UNSAT** planted-contradiction instances (`R5-UNSAT` negative control -> MUST report `0%` false-SAT!).
  - **CMOS Silicon Reality Sweep:** Inject multiplicative per-gate conductance mismatch `delta in {0%, 5%, 10%, 20%}` + additive thermal voltage noise `sigma_th in {0.0, 0.01, 0.05}` to empirically find the **silicon mismatch breakdown cliff**!
  - **Matched Discrete Baselines on IDENTICAL Instances:**
    - `B0_random_walk`: uniform random flip baseline
    - `B1_walksat`: standard WalkSAT (matched evaluation budget)
    - `B2_dpll`: exact DPLL with unit propagation (exact ground-truth oracle + branch count!)
  - Measure: solve rate, exact median ODE steps / discrete flips, wall time, false-SAT rate (`0%` mandatory via exact clause verifier!), and mismatch degradation curve!
  - **R5 Negative Controls:** (a) UNSAT contradiction instances -> `0%` false-SAT; (b) sign-flipped gradient / anti-dissipative conductance -> solve rate collapses!

### 2. Arm D (`fluid_physarum_sim.py`): Fluid-Surge Path Optimization (Darcy `p=2` vs Turbulent `p=3` vs *Physarum* Erosion `p -> 1+` vs Reflected Back-Pressure)
- Generate `30` deterministic chaotic porous/maze weighted graphs (`V in {100, 300, 600}`, dead-end branch fraction `50%..75%`, multiple competing parallel corridors + adversarial wide-entrance blind-trap corridors!) PLUS `10` disconnected graphs (`R5-DISCONN` negative control -> must detect zero flux / infeasibility!).
- Implement and compare **4 physical fluid operators + 2 discrete baselines** on IDENTICAL graphs:
  1. `F_darcy_p2`: Static linear Darcy/Poiseuille flow (`Bq = s`, `q_e = G_e (p_u - p_v)`, minimizing `sum q_e^2 / G_e`).
  2. `F_turbulent_p3`: Nonlinear Darcy-Weisbach turbulent drag (`p = 3` p-Laplacian IRLS minimizing `sum R_e |q_e|^3`).
  3. `F_physarum_p1`: Adaptive hydraulic erosion / *Physarum polycephalum* (`dG_e/dt = |q_e|/L_e - gamma * G_e`, exact Bonifaci-Mehlhorn-Varma IRLS converging to `l1` shortest path!).
  4. `F_backpressure`: Transient wavefront + acoustic back-pressure reflection (dead-end pressure spikes `R_e <- R_e * alpha` immediately propagate upstream, pruning blind traps before exhausting them!).
  5. `B0_bfs` & `B1_dijkstra` (exact shortest-path ground-truth oracle!).
- Also verify **Exact-Q *Physarum* LP Solve** (`fractions.Fraction` conservation check `|Bq - s| == 0` exact!) on a small positive LP / flow graph confirming exactness!
- Measure & verify all 4 Kill-Gates (`KG-D1..D3`):
  - Exact Kirchhoff conservation residual `max |Bq - s|` (`< 1e-10` float, `== 0` in exact-Q).
  - Shortest-path optimality gap of `F_physarum_p1` vs exact `B1_dijkstra` (`<= 1e-5` on 100% of connected graphs!).
  - **Dead-branch & suboptimal-corridor wasted flux fraction** (proving quantitatively how `F_physarum_p1` collapses wasted flux to `< 1-5%` while `F_darcy_p2` splits flux across suboptimal open corridors and `F_turbulent_p3` load-balances across bottlenecks!).
  - Adversarial blind-trap wasted edge evaluations: `F_backpressure` vs `B0_bfs`!

### 3. Tests, Verdict, Publication Report, & Safety Scan
- Write `test_arm_bd.py` (`unittest`, `0` bare `assert`s) passing **3x `-I`** (`-I -B`, `-I -O -B`, `-I -B -W error`), testing all R5 negative controls, exact conservation, exact Dijkstra parity, `0%` false-SAT, and `ARM_BD_VERDICT.json` consistency.
- Write `ARM_BD_VERDICT.json` and publication-grade `ARM_BD_REPORT.md` (complete comparison tables, CMOS mismatch breakdown curve, fluid regime sweep `p -> 1+` vs `p=2` vs `p=3` vs back-pressure, honest Law-4 `N0` citations & Law-5 non-local AND-coupling obstruction).
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum" --safety-scan` -> PASS!
- Write `<=18` line receipt `$HOME/Projects/expedition/scratch/S256_ARM_BD_RECEIPT.md` with key Arm B & Arm D tables, R5 results, `3x -I` counts, `audit-check` PASS, and SHA-256 hashes.
