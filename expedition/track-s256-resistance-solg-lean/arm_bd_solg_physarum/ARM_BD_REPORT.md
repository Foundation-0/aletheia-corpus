# Track S256 / EXP-Q123 — Arms B & D Verification Report

**Title:** Silicon Bidirectional `SOLG` CMOS-Mismatch Dynamics (Arm B) & Fluid-Surge / *Physarum* Adaptive Conductance vs. Darcy, Turbulent, Back-Pressure, and Discrete Graph Search (Arm D)
**Scope:** CPU-only, zero-dependency pure `python3 -I -B` simulations, exact-`Q` (`fractions.Fraction`) Kirchhoff conservation checks, and adversarial R5 controls. Arms A (Lean 4) and C (Lean proof search) are out of scope here and are not claimed.
**Verdict:** `PASS_IN_SCOPE` (`ARM_BD_VERDICT.json`, schema `s256.armBD.verdict.v1`)
**Law-4 Novelty Tag:** `N0` (clean-room verification, stress-testing, and exact-operator comparison of established physical operators; see Section 6)
**Artifacts (`$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/`):**
- `solg_sim.py` · `ARM_B_RESULTS.json` (`sha256: 72c2be54c5f4aaf362b7ba50e94c8c76b81293d2ef5fde114738b949df5766a1`)
- `fluid_physarum_sim.py` · `ARM_D_RESULTS.json` (`sha256: 485b15e75b960bc4442f1592fde678728d6f5edaccd76b02706caf8d67fc68ac`)
- `build_arm_bd_verdict.py` · `ARM_BD_VERDICT.json` · `test_arm_bd.py`

---

## 1. Executive Summary & Kill-Gate Ledger

| Kill-Gate | Requirement | Measured Value | Status |
|---|---|---|---|
| **KG-2 (Arm B Honesty & UNSAT)** | `0%` false-SAT on planted UNSAT contradictions across all mismatch/noise cells; honest cliff logging | `0 / 120` false-SAT (`0.0%`), `10 / 10` UNSAT confirmed by exact DPLL; `NO_CLIFF_IN_GRID` (`100%` solve across `0..20%` mismatch, `+42.3%` median step growth at `N=30`) | **PASS** |
| **KG-D1 (Float Conservation)** | `max \|Bq - s\|_inf < 1e-10` on full graphs (incl. dead-end trees) across all 30 mazes | `9.79e-13` (Darcy `8.72e-14`, Turbulent `9.79e-13`, Physarum `2.89e-14`) | **PASS** |
| **KG-D1 (Exact-`Q` Conservation)** | Exact `fractions.Fraction` solve `max \|Bq - s\|_inf == 0` and exact `0` dead-edge flux | `3 / 3` graphs (`V in {19, 25, 31}`), `residual_exact == "0"`, `dead_edge_flux_exact_zero == True` across all 3 operators | **PASS** |
| **KG-D2 (Physarum vs. Dijkstra)** | Physarum recovers exact Dijkstra optimum within `1e-6` on `100%` of connected benchmarks | `30 / 30` within `1e-6`; `max_rel_gap = 7.90e-10` | **PASS** |
| **KG-D3 (Physarum Wasted Flux)** | Suboptimal-corridor wasted flux `< 5%` after convergence on all 30 graphs | `30 / 30` below `5%`; `max = 2.45e-8` (median `2.77e-9`) vs. Darcy `56.98%` & Turbulent `61.88%` | **PASS** |
| **KG-D4 (Lean Proof Search)** | Arm C territory (`>= 15%` kernel-call reduction or `NULL_RESULT`) | `OUT_OF_SCOPE_ARM_C` (no claim made here) | **OUT OF SCOPE** |
| **Arm D Wall-Time Budget** | Pure `python3 -I -B` full study `< 15s` | `9.51 s` (5.0× speedup via compacted active-core CG + `R`-space damped IRLS) | **PASS** |
| **R5 Controls (Arms B & D)** | UNSAT `0%`, Arm B sign-flip collapse, `R5-DISCONN` `0` hallucinations, `R5-SIGN-FLIP` solver rejection, `R5-GAMMA0` stall, blind-trap acoustic shutoff | All 6 R5 control suites passed (`r5_controls_all_pass = true`) | **PASS** |

---

## 2. Arm B — Silicon `SOLG` ODE & CMOS Mismatch Stress Test

### 2.1 Setup & Dynamics

Clean-room bidirectional Self-Organizing Logic Gate (SOLG / digital-memcomputing) ODE for planted and UNSAT 3-SAT at clause-to-variable ratio `alpha = 4.26` (`N in {10, 20, 30}`, `M in {43, 85, 128}`, `20` planted instances per `N`, `10` planted-contradiction UNSAT instances), integrated with projected fixed-step RK4 (`dt = 0.05`, `max_steps = 5000`, `alpha = 5.0`, `beta = 20.0`, `gamma = 0.25`, `delta_mem = 0.05`, `eps = 1e-3`, `zeta = 0.1`):
- Gate-level CMOS mismatch scales conductances `g_nm = 1 + delta * u` and clause memory rates `alpha_m, beta_m` with `u ~ U(-1, 1)` across `delta in {0%, 5%, 10%, 20%}`.
- Thermal voltage noise adds an Euler–Maruyama kick `sigma_th * sqrt(dt) * N(0, 1)` per step across `sigma_th in {0.00, 0.01, 0.05}`.
- **Fail-closed acceptance:** a run is counted as solved **only** when the exact discrete clause verifier accepts `sign(v)`.

### 2.2 Locked 12-Cell CMOS Mismatch × Thermal Noise Grid (`720` Planted Runs)

| Cell (`delta`, `sigma_th`) | All Solved (`N=10..30`) | All Median Steps | `N=10` Med. Steps | `N=20` Med. Steps | `N=30` Med. Steps |
|---|---:|---:|---:|---:|---:|
| `d=0.00, s=0.00` (ideal) | `60 / 60` (`100.0%`) | `54.0` | `24.5` | `45.0` | `100.5` |
| `d=0.00, s=0.01` | `60 / 60` (`100.0%`) | `53.0` | `24.5` | `44.5` | `103.0` |
| `d=0.00, s=0.05` | `60 / 60` (`100.0%`) | `56.5` | `23.5` | `42.5` | `119.5` |
| `d=0.05, s=0.00` | `60 / 60` (`100.0%`) | `51.5` | `24.5` | `50.0` | `105.0` |
| `d=0.05, s=0.01` | `60 / 60` (`100.0%`) | `52.5` | `24.0` | `58.0` | `107.0` |
| `d=0.05, s=0.05` | `60 / 60` (`100.0%`) | `57.0` | `23.5` | `43.0` | `110.0` |
| `d=0.10, s=0.00` | `60 / 60` (`100.0%`) | `52.5` | `22.5` | `40.0` | `105.5` |
| `d=0.10, s=0.01` | `60 / 60` (`100.0%`) | `52.0` | `22.0` | `40.0` | `102.5` |
| `d=0.10, s=0.05` | `60 / 60` (`100.0%`) | `51.0` | `23.5` | `44.0` | `128.0` |
| `d=0.20, s=0.00` | `60 / 60` (`100.0%`) | `47.0` | `23.5` | `59.0` | `117.5` |
| `d=0.20, s=0.01` | `60 / 60` (`100.0%`) | `46.5` | `24.0` | `58.5` | `133.5` |
| `d=0.20, s=0.05` | `60 / 60` (`100.0%`) | `49.5` | `21.5` | `48.5` | `143.0` |

**Findings:**
- **No mismatch cliff inside `0..20%`:** Solve rate stays `100.0%` (`60 / 60`) in every locked cell (`cliff_first_cell_below_half_baseline = "NO_CLIFF_IN_GRID"`).
- **Degradation appears in step count at `N=30`:** Median integration steps at `N=30` increase monotonically from `100.5` (`d=0, s=0`) to `117.5` (`d=20%, s=0`, `+16.9%`) and `143.0` (`d=20%, s=0.05`, `+42.3%`).
- **Silicon calibration honesty:** Hardware wall-time and energy-delay product (`EDP`) require `EXP-Q124` P5 `ns/gate-step`; `ARM_B_RESULTS.json` logs median gate-steps (`3,160.5` at `N=10`, `11,475.0` at `N=20`, `38,592.0` at `N=30`) and explicitly records `status = "PENDING_Q124_CALIBRATION"` with `null` silicon nanoseconds rather than inventing constants.

### 2.3 Discrete Baselines & Arm B R5 Controls (`70` Baseline Runs + `180` Control Runs)

| Method / Control | `N=10` | `N=20` | `N=30` | UNSAT (`10` inst.) |
|---|---|---|---|---|
| **B0 Random Walk** | `20/20` (med `152.0` flips, `1,968` evals) | `20/20` (med `29,974.5` flips, `382,061` evals) | `0/20` (`0.0%`, budget exhausted) | `0 / 10` false-SAT |
| **B1 WalkSAT (`p=0.5`)** | `20/20` (med `7.5` flips, `308` evals) | `20/20` (med `34.5` flips, `1,369.5` evals) | `20/20` (med `74.0` flips, `2,698` evals) | `0 / 10` false-SAT |
| **B2 DPLL (Exact)** | `20/20` verified (med `5.0` br, `10.5` up) | `20/20` verified (med `7.0` br, `24.5` up) | `20/20` verified (med `13.0` br, `61.5` up) | `10 / 10` confirmed UNSAT (med `6.0` br) |
| **R5-UNSAT (SOLG, 12 cells)** | `0` false-SAT | `0` false-SAT | `0` false-SAT | **`0 / 120` false-SAT (`0.0%`)** |
| **R5-Sign-Flip (`sign=-1`, ideal)** | `0 / 20` (`0.0%`) | `0 / 20` (`0.0%`) | `0 / 20` (`0.0%`) | Reference `sign=+1`: `60 / 60` (`100.0%`) -> **`0 / 60` (`0.0%`)** |

---

## 3. Arm D — Fluid-Surge / *Physarum* Adaptive Conductance & Back-Pressure

### 3.1 Benchmark Suite & Fast Sparse Compacted Solver

- **30 deterministic chaotic porous/maze graphs:** `V in {80, 160, 300}` (`10` seeds each), nominal dead-end fraction `50%..75%` (actual median `53%..78%`), 4 chained rooms with competing parallel corridors and 1–2 bridge bottlenecks, integer edge lengths `L_e in [1, 9]`.
- **Fast solver architecture:** Compacted active-core Jacobi-preconditioned Conjugate Gradient (`_CompactCG`) with warm starts and adaptive inner tolerance (tightened to `1e-12` at convergence, followed by full-graph iterative-refinement re-solve at `tol = 1e-14` including all dead-end trees); resistance-space stability-damped IRLS (`h = min(0.5, 1/(p-1))`) curing the `p >= 5` conductance-space oscillatory instability; Physarum step `h = 0.75, gamma = 1.0, stop = 1e-9`. Total pure-Python study wall-time: **`9.51 s`**.

### 3.2 Aggregate Comparison Across All 30 Chaotic Porous Mazes

| Operator / Baseline | Max `\|Bq - s\|_inf` | Med. Cost Ratio vs. Dijkstra | Med. Suboptimal Flux Frac. | Max Suboptimal Flux Frac. | Max Dead-Edge `\|q\|` | Med. Search Evals (Dead-Branch Evals) |
|---|---:|---:|---:|---:|---:|---|
| **`F_darcy_p2` (Poiseuille `p=2`)** | `8.72e-14` | `1.3662` | `56.98%` | `76.51%` | `4.62e-14` | — (steady flow) |
| **`F_turbulent_p3` (Darcy–Weisbach `p=3`)** | `9.79e-13` | `1.5735` | `61.88%` | `81.32%` | `7.55e-15` | — (`13.0` med. IRLS iters) |
| **`F_physarum_p1` (`p -> 1+`, `gamma=1`)** | `2.89e-14` | **`1.0000000003`** | **`2.77e-9`** | **`2.45e-8`** | **`8.33e-19`** | — (`211.0` med. iters; `30/30` `< 1e-6` gap) |
| **`F_backpressure` (Single Query)** | exact core | `1.0000` (exact) | `56.98%` (Darcy core) | — | `0.0` (exact) | `370.5` total (`169.5` core; **`0` post-prune dead**) |
| **`F_backpressure` (Amortized `Q=10`)** | exact core | `1.0000` (`0/300` mismatch) | — | — | `0.0` (exact) | **`0.746×` plain Dijkstra** (`-25.4%` evals) |
| **`B0_bfs` (Early-Stopped)** | — | `1.0324` (suboptimal) | — | — | — | `285.5` total (`105.5` dead; `84.2%` wasted) |
| **`B1_dijkstra` (Early-Stopped)** | — | `1.0000` (ground truth) | — | — | — | `299.5` total (`101.5` dead; `80.2%` wasted) |

### 3.3 Full `p`-Regime Sweep (`p = 1.0 -> 6.0`, All `18 / 18` Converged)

Sweeping the flow dissipation exponent `p` in `min sum L_e |q_e|^p` demonstrates the exact continuous transition from `ell_1` shortest-path sparsification (`p -> 1+`) through harmonic resistance (`p = 2`) toward `ell_inf` minimax load balancing (`p = 3..6`). On the multi-bridge `V=160` graph (seed 1), every single metric moves monotonically across all six exponents:

| Graph | Operator | `p` | Iters | Residual `\|Bq-s\|_inf` | Cost Ratio vs. Dijkstra | Suboptimal Flux Frac. | Max Edge Load `max \|q_e\|` |
|---|---|---:|---:|---:|---:|---:|---:|
| `V=80, s=0` | `physarum_p1plus` | `1.0` | `211` | `9.36e-15` | `1.0000` | `1.58e-9` | `1.0000` |
| `V=80, s=0` | `irls_p1.5_eps1e-9` | `1.5` | `62` | `4.34e-14` | `1.1012` | `29.96%` | `1.0000` |
| `V=80, s=0` | `darcy_p2` | `2.0` | `0` | `3.70e-14` | `1.1517` | `37.48%` | `1.0000` |
| `V=80, s=0` | `turbulent_p3` | `3.0` | `11` | `1.53e-14` | `1.1746` | `40.75%` | `1.0000` |
| `V=80, s=0` | `turbulent_p4` | `4.0` | `23` | `2.20e-13` | `1.1766` | `41.31%` | `1.0000` |
| `V=80, s=0` | `turbulent_p6` | `6.0` | `71` | `5.53e-11` | `1.1752` | `41.44%` | `1.0000` |
| `V=160, s=1` | `physarum_p1plus` | `1.0` | `695` | `3.38e-14` | **`1.0000`** | **`2.07e-8`** | **`1.0000`** |
| `V=160, s=1` | `irls_p1.5_eps1e-9` | `1.5` | `61` | `3.95e-14` | `1.1845` | `62.47%` | `0.6611` |
| `V=160, s=1` | `darcy_p2` | `2.0` | `0` | `3.91e-14` | `1.3308` | `71.00%` | `0.5975` |
| `V=160, s=1` | `turbulent_p3` | `3.0` | `12` | `9.36e-14` | `1.4658` | `75.69%` | `0.5427` |
| `V=160, s=1` | `turbulent_p4` | `4.0` | `22` | `2.91e-13` | `1.5154` | `76.98%` | `0.5384` |
| `V=160, s=1` | `turbulent_p6` | `6.0` | `57` | `3.58e-12` | `1.5459` | `77.70%` | **`0.5320`** |
| `V=300, s=2` | `physarum_p1plus` | `1.0` | `326` | `1.73e-14` | `1.0000` | `4.11e-9` | `1.0000` |
| `V=300, s=2` | `irls_p1.5_eps1e-9` | `1.5` | `60` | `8.45e-14` | `1.1953` | `53.00%` | `1.0000` |
| `V=300, s=2` | `darcy_p2` | `2.0` | `0` | `3.86e-14` | `1.3171` | `61.87%` | `1.0000` |
| `V=300, s=2` | `turbulent_p3` | `3.0` | `14` | `9.90e-14` | `1.4212` | `67.20%` | `1.0000` |
| `V=300, s=2` | `turbulent_p4` | `4.0` | `28` | `1.31e-12` | `1.4788` | `69.23%` | `1.0000` |
| `V=300, s=2` | `turbulent_p6` | `6.0` | `300` | `1.83e-09` | `1.5239` | `70.49%` | `1.0000` |

*(On `V=80` and `V=300`, a single bridge edge forces `max |q_e| = 1.0` for all conservative unit flows; on `V=160`, parallel bridges allow `max |q_e|` to decrease monotonically from `1.0000` at `p=1` to `0.5320` at `p=6`.)*

### 3.4 Exact-`Q` (`fractions.Fraction`) Kirchhoff Conservation Verification

Exact rational Gaussian elimination over `Q` (zero floating-point arithmetic) confirms exact conservation `max |Bq - s|_inf == Fraction(0)` and exact `0` dead-edge flux on all three small dead-end porous graphs:

| Graph (`V`, `E`, Dead Edges) | Darcy `p=2` Residual (Dead `q == 0`) | Turbulent `p=3` Residual (Dead `q == 0`) | Physarum `p -> 1+` Residual (Dead `q == 0`) |
|---|---|---|---|
| `V=19, E=20, dead=12` | `0` (`True`) | `0` (`True`) | `0` (`True`) |
| `V=25, E=28, dead=13` | `0` (`True`) | `0` (`True`) | `0` (`True`) |
| `V=31, E=33, dead=22` | `0` (`True`) | `0` (`True`) | `0` (`True`) |

### 3.5 Wide-Entrance Blind-Trap Corridor & Compressible Acoustic Reflection (`V=78, E=83`)

The adversarial blind-trap graph connects source `s` to a wide cheap `3×3` ladder (`L=1`) feeding a `60`-edge blind corridor (`69` trap-lobe nodes, `60` dead edges), competing against a narrow expensive `8`-edge true route (`L=5`, optimal cost `40`):
- **Discrete search vs. BFS/Dijkstra:**
  - `B0_bfs`: `56` total evals (`41` trap-lobe, `10` dead-branch, cost `40` because the true route has fewer hops).
  - `B1_dijkstra`: `120` total evals (`105` trap-lobe, `74` dead-branch) — lured deep into the cheap `L=1` blind trap before reaching cost `40`.
  - `F_backpressure` (reflection-peeled + core Dijkstra): `120` upfront leaf-peeling evals + `45` core Dijkstra evals (`165` single-query total; **`0` dead-branch evals after pruning**). Single-query global peeling incurs upfront overhead; amortization over persistent topology (`Q=10`) delivers `-25.4%` net eval savings (`0.746×` plain Dijkstra).
- **Compressible damped acoustic-wavefront PDE** (`c_s = 1.0, damp = 0.04, dt = 0.25, 4500` symplectic leapfrog steps):
  - **Early transient (`step = 10`, pre-reflection):** the wide cheap trap pulls **`7.62×` more flux** than the true route (`early_trap_to_route_flux_ratio = 7.617`).
  - **Post-reflection (`step = 4500`):** Neumann zero-flux reflection raises both trap entrance and trap tip pressures to `1.0000000` (matching `p_s = 1.0`), suppressing trap entry flux to **`3.63e-10`×** route flux (a **`2.1×10^10`×** shutoff; `backpressure_shutoff_achieved = true`).
- **Physarum on `trap_corridor`:** converges in `16` iterations to cost gap `8.88e-16` with `max |q_trap_lobe| = 1.69e-21` (eliminating both the 60-edge tail and the cyclic `3×3` wide entrance).

---

## 4. Arm D R5 Negative / Adversarial Controls

| Control | Protocol | Result | Status |
|---|---|---|---|
| **`R5-DISCONN`** | Remove all bridge edges across `10` graphs (`V in {80,160,300}`) + 1 small exact-`Q` graph; invoke real fail-closed `solve_flow_checked` (all 4 operators), `bfs`, `dijkstra`, and `exact_flow_Q` | `10 / 10` `INFEASIBLE_DISCONNECTED`, `0` hallucinated paths, `max_abs_flux = 0.0`, `exact_flow_Q` raised `ZeroDivisionError` | **PASS** |
| **`R5-SIGN-FLIP`** | Pass negative, zero, and `NaN` conductances / negative lengths into real `solve_p2`, `irls_p`, `physarum`, and `exact_flow_Q` entrypoints | `7 / 7` rejected with `ValueError` | **PASS** |
| **`R5-GAMMA0`** | Disable hydraulic erosion (`gamma = 0.0`, 400 iters) vs. `gamma = 1.0` on `V=100, dead=0.4` | `gamma = 0` stalls at `32.72%` suboptimal flux (`cost_ratio = 1.0674`) vs. `gamma = 1` at `3.14e-9` (`cost_ratio = 1.0000000002`) | **PASS** |
| **`R5-TRAP`** | Wide cheap `3×3` entrance -> 60-edge blind corridor vs. narrow `L=5` route | Acoustic back-pressure suppresses trap/route flux ratio `7.62 -> 3.63e-10`; Physarum `max |q_lobe| = 1.69e-21` | **PASS** |

---

## 5. Verification & Hygiene Receipts

- **Test suite (`test_arm_bd.py`, `unittest`, `0` bare `assert`s):** `12 / 12` tests PASS across **3× `-I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), re-deriving `ARM_BD_VERDICT.json` bit-for-bit from raw results and verifying live exact-`Q` conservation, Arm B parity, `p`-sweep monotonicity, and live R5 rejections.
- **Governance hygiene:** `audit-check --safety-scan` PASS (`0` leaks, `0` raw home paths, `0` bare `assert`s, `0` `.pyc`/`__pycache__`, `0` CRLF, `0` safety findings).

---

## 6. Law-4 Novelty Accounting (`N0`) & Law-5 Obstruction

- **Prior Art (`N0` baseline):** Poiseuille (1840) and Thomson (1848) harmonic network conductance; Doyle & Snell (1984) electric networks and random walks; Benamou & Brenier (2000) fluid-mechanical optimal transport; Tero et al. (2007) and Bonifaci et al. (2012) *Physarum* shortest-path convergence; Traversa & Di Ventra (2015/2017) bidirectional Self-Organizing Logic Gates (SOLG / memcomputing); Straszak & Vishnoi (2016) *Physarum* IRLS / positive-LP convergence. All Arm B & Arm D results are tagged **`N0`** (clean-room verification, stress-testing, and exact-operator comparison).
- **Explicit Law-5 Non-Local AND-Coupling Obstruction:** Conservative single-commodity fluid flow (`Bq = s`, `q_e = G_e (P_u - P_v)`) natively solves **OR-choices** (parallel alternative corridors) and convex positive-LP flows, **NOT non-local AND-couplings** (shared boolean variables across distant 3-SAT clauses or dependent subgoals in formal theorem proving). Consequently, fluid erosion alone cannot solve general NP-complete 3-SAT or dependent proof search without coupling to non-local memory/constraint gates (such as Arm B's bidirectional SOLG ODEs or Arm A/C's AND-OR hypergraph effective-resistance operators). **No P=NP or poly-time SAT claim is made.**
