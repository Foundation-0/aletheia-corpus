# LPI-284B-R2 (Finisher — Pure Opus 5.6): Verge-ACO Prototype & Controlled 20-Seed Holm-Bonferroni Ablation Benchmark

**Domain:** Pure combinatorial optimization, metaheuristic algorithms (Ant Colony Optimization — AS/ACS/MMAS/HCF/Physarum), exact rational linear algebra (`LDL^T`, RREF pivot/support search, proof-DAG orbit caching), and controlled multi-seed statistical ablation benchmarking.

## Time-Boxed Finisher Mandate (CRITICAL: Complete All Deliverables Within 900s!)
Your previous run under `--thinking max` timed out at 600s before writing files. In this 900s `--thinking high` run, spend **at most 120s** reading context, write `verge_aco_proto.py` and `bench_verge_aco_obstructions.py` by `t=350s`, run the 20-seed benchmark + 3-mode R4 check by `t=650s`, and write all reports/receipts cleanly with >=200s to spare!

## Local Context to Inspect Briefly
1. `[REDACTED_SECRET:unix_home_path]/Projects/verge/` (`README.md`, `verge/lakatos.py`, `verge/ef_compression.py`, `verge/exact.py`)
2. **Parallel Theory Stream JUST COMPLETED (11,422 exact checks PASS):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/THEORY_VERGE_ACO_ASTRA.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/verify_verge_aco_theory.py`
   *(Notice its exact theoretical result: greedy & scalar edge-local ACO cost `m(m^2+2)`, single ablations `no_anti` / `no_leverage` cost `Theta(m^2)`, while **orbit-level negative anti-pheromone + leverage-weighted electrical routing** costs `m(7/2 + 1/(2m) - 2/(m+1)) < 3.5 m`! Test this EXACT mechanism alongside canonical ACO variants in your empirical benchmark!)*

## Deliverables (Strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/`)
1. **`verge_aco_proto.py`**:
   - Clean, self-contained, zero-external-dependency Python 3 prototype implementing exact-oracle-coupled `Verge-ACO` with modular switchable operators:
     - `hcf_mirror_ascent` (Hyper-Cube Framework convex mirror ascent / MMAS clamping `tau in [tau_min, tau_max]`)
     - `acs_local_evap` (ACS step-level local evaporation for intra-wave path diversity)
     - `orbit_antipheromone` (1 negative update per obstruction orbit / symmetry-quotient dead branch)
     - `leverage_electrical_flow` (Physarum / leverage-weighted electrical conductance routing on DAG/support edges)
     - `exact_oracle_firewall` (exact `int`/`Fraction` `LDL^T` / RREF feasibility & residual check — ZERO heuristic leakage into certified outputs!)
   - Include `--self-test` verifying soundness firewall, tamper rejection, and 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, ZERO bare `assert`s — `raise RuntimeError(...)`).

2. **`bench_verge_aco_obstructions.py`** & **`BENCH_RESULTS_LPI284B.json`**:
   - Controlled **20-seed, equal-evaluation-budget** benchmark across **4 realistic mathematical obstruction suites** (grounded in Verge):
     - **Suite 1:** Branching proof-DAG obstruction discovery (`m = 4, 6, 8` with symmetry orbits & deceptive traps)
     - **Suite 2:** Exact rational `LDL^T` / SOS cone-rounding support search (`Q_MM` / `Q_WCS`-style deceptive pencils)
     - **Suite 3:** `M13`-style sparse rational RREF nullspace / syzygy pivot discovery
     - **Suite 4:** Matched scrambled-oracle null control + destructive-interference check
   - Compare **8 solvers** under identical evaluation budgets per seed:
     1. `random_null`
     2. `verge_greedy_retry`
     3. `aco_scalar_mmas`
     4. `aco_hcf_acs`
     5. `aco_physarum_flow`
     6. `verge_aco_no_antipher` (ablation: drop orbit anti-pheromone)
     7. `verge_aco_no_leverage` (ablation: drop leverage-weighted electrical routing)
     8. `verge_aco_full` (orbit anti-pheromone + leverage electrical flow + HCF clamping + exact Verge firewall)
   - Compute paired exact permutation p-values + **Holm-Bonferroni (`m/(B+1)`)** adjustment across all 20 seeds, median/IQR evals, solve rates, wall-clock overhead, and tag every operator honestly: **`SURVIVES_HOLM`**, **`DECORATIVE_KILL`**, or **`DESTRUCTIVE_INTERFERENCE`**!

3. **`REPORT_LPI284B_BENCHMARK.md`** & **`RECEIPT_LPI284B_BENCH.md`** (**strictly <= 30 lines**):
   - Receipt must state: Verdict, 8-solver table across Suites 1–4, Holm-surviving vs killed components, destructive-interference status, proto/bench SHA-256, and 3-mode R4 stdout SHA-256.
