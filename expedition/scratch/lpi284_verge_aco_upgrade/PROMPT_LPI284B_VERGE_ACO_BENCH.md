# LPI-284B (GREEN Combinatorial Optimization & Systems): Executable `Verge-ACO` Prototype & Controlled Head-to-Head Ablation Benchmark

**Domain:** Pure combinatorial optimization, graph Laplacians / effective electrical conductance, Extended-Frege proof-DAG compression, exact quadratic-form `LDL^T` search, and statistical ablation engineering.

## Primary Codebase to Inspect
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/verge/` directly:
- `README.md`
- `verge/exact.py`, `verge/lakatos.py`, `verge/ef_compression.py`, `verge/reverse_math.py`, `verge/cli.py`
- `tests/` (existing test patterns and exact-`Q` helpers)

## Objective
Build a clean, self-contained, plug-compatible Python prototype **`verge_aco_proto.py`** that upgrades `Foundation-0/verge`'s single-trajectory search loop with a mathematically braided **Obstruction-Dual Kirchhoff-Conductance Ant-Flow Engine (`Verge-ACO`)**, and test honestly via a rigorous **controlled head-to-head benchmark + ablation suite (`bench_verge_aco_obstructions.py`)** whether the braid is **genuinely strictly better than the sum of its parts** on hard combinatorial/algebraic obstruction landscapes (or honestly falsify any decorative component!).

### 1. Core `Verge-ACO` Prototype (`verge_aco_proto.py`)
Implement a clean, modular, deterministic-seeded (`random.Random(seed)`) engine combining four explicitly toggleable components (so every single component can be cleanly ablated!):
1. **`quotient_anti_pheromone` (`tau^-`):** When an exact oracle (`LDL^T` refutation `v^T M v < 0`, constraint violation, or `DI-1` rejection) kills a candidate trajectory, hash its **canonical symmetry/obstruction quotient class** and deposit repulsive resistance `tau^-` on the entire equivalence class, carving laminar least-resistance channels around dead ends.
2. **`kirchhoff_conductance` (Effective-Resistance Leverage + ACS Local Evaporation):** Maintain search-graph conductances `g_e`, compute effective-resistance leverage `g_e * R_eff(e)` via exact/Laplacian solve (or Schur-complement reduced graph), and combine with ACS local evaporation + MMAS/HCF clamping `[tau_min, tau_max]` so ants split cleanly across high-leverage structural bridges instead of collapsing into hubs.
3. **`di1_pareto_colonies` (Multi-Basis Vector Pheromone + Destructive-Interference Splitter):** Maintain separate pheromone channels across competing objectives (e.g., exact feasibility/slack vs DAG compression size vs axiom/complexity budget), triggering a bridge colony when reinforcing objective A degrades objective B.
4. **`dual_oracle_visibility` (`eta_e`):** Feed exact primal/dual obstruction slacks (negative `LDL^T` pivot magnitudes, constraint margins, degree/cut leverage) directly as transition visibility — while enforcing a **strict soundness firewall** (every accepted solution is independently verified by an exact `int`/`Fraction` oracle!).

### 2. Controlled Head-to-Head Benchmark & Ablation Suite (`bench_verge_aco_obstructions.py`)
Test across **3 genuinely hard, non-toy mathematical obstruction landscapes** (each with **`20` held-out seeds**, matched evaluation budget = identical number of exact oracle calls per solver!):
- **Bench 1 (Multi-Branch Indefinite `LDL^T` Lakatosian Tightening Trap):** High-dimensional parameterized symmetric quadratic forms `M(alpha)` with deceptive symmetry-equivalent refutation basins (directly modeled on `verge/exact.py` + `verge/lakatos.py`), where greedy single-path tightening gets trapped in suboptimal or infeasible subspaces.
- **Bench 2 (Extended-Frege Proof-DAG Compression + `DI-1` Inflation Traps):** Combinatorial formula/circuit DAG compression modeled on `verge/ef_compression.py` (`M3`) with competing rewrite orders and `DI-1` guard penalties where greedy compression stalls at a local plateau.
- **Bench 3 (Live Combinatorial Extremal Obstruction Landscape):** Real discrete search over **odd-girth-constrained / `C_3,C_5`-free edge-weighted graph partitions & Brouwer Laplacian eigenvalue-sum extremal perturbations** (and/or discrete 4-leg non-star-tree subadditive weight search), measuring exact best certified score (`Fraction` / exact integer witness) and exact time-to-escape flat failure plateaus!

Compare **8 matched solvers under identical oracle-call budgets**:
1. `vanilla_verge_greedy` (single-trajectory baseline)
2. `vanilla_aco_mmas` (standard scalar MMAS/ACS ACO baseline)
3. `random_restart_sa` (matched null / simulated annealing control)
4. `verge_aco_full` (all 4 braided components)
5. `ablate_no_quotient_anti` (`verge_aco_full` minus quotient anti-pheromone)
6. `ablate_no_kirchhoff` (`verge_aco_full` minus Kirchhoff/effective-conductance leverage)
7. `ablate_no_di1_pareto` (`verge_aco_full` minus Pareto `DI-1` bridge splitting)
8. `ablate_no_dual_visibility` (`verge_aco_full` minus exact dual-oracle visibility)

Compute exact **Holm-Bonferroni corrected permutation p-values (`m / (B + 1)`, `B = 2000`, deterministic seed)** comparing `verge_aco_full` vs every baseline and every ablation! Explicitly classify each component as **`SURVIVED_ESSENTIAL`**, **`SYNERGISTIC`**, or **`DECORATIVE_KILL`** — zero cherry-picking, zero hype!

### 3. Strict Hygiene & R4 Parity
- ZERO bare `assert`s (`raise RuntimeError(...)` on failure).
- Both `verge_aco_proto.py` (with `--self-test`) and `bench_verge_aco_obstructions.py` must run cleanly under ALL 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with bit-identical deterministic stdout SHA-256 and runtime `<= 45s` per mode.
- Do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/verge/` git working tree yet (keep all files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/`).

## Deliverables (Strictly Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/`)
- `verge_aco_proto.py` (clean, reusable, plug-compatible with `Foundation-0/verge`)
- `bench_verge_aco_obstructions.py` + `BENCH_RESULTS_LPI284B.json`
- `REPORT_LPI284B_BENCHMARK.md` (full tables, exact Holm `p`-values, component kill/keep verdicts, honest limits, and concrete recommendation for which components to merge into `Foundation-0/verge`)
- `RECEIPT_LPI284B_BENCH.md` (**strictly <= 35 lines**: Verdict, per-benchmark wins & Holm `p`-values, keep/kill table for all 4 components, script SHA-256s, 3-mode R4 stdout SHA-256).
