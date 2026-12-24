# LPI-285 (GREEN Pure Metaheuristic Optimization & Exact Certificate Search): Bees Algorithm x Ant Colony Optimization x Verge (`Verge-BeeACO`)

**Domain:** Pure combinatorial optimization, metaheuristic algorithms (Bees Algorithm — Pham et al., Ant Colony Optimization — Dorigo/Stutzle/Blum, Physarum electrical flow), exact rational linear algebra (`LDL^T`, RREF pivot/support search, SOS/PSD rounding), and controlled multi-seed statistical ablation benchmarking.

## Local Context to Inspect
1. `[REDACTED_SECRET:unix_home_path]/Projects/verge/` (`README.md`, `verge/*.py`, `verge_phys_v2/`) — our exact-verification engine (`LDL^T`, `M13` RREF tightening, `M2+M3` symmetry quotient & EF DAG, `DI-1` axiom-inflation guard, `M9` Lean 4 auditor).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/` — inspect whatever files have already landed from the parallel ACO streams (`verify_verge_aco_theory.py`, `THEORY_VERGE_ACO_ASTRA.md`, `verge_aco_proto.py`, `REPORT_LPI284B_BENCHMARK.md` if present; do NOT block waiting if one is still running).

## Scientific Objective (Exact-Operator Braiding — Zero Vocabulary Smuggling!)
Strip the **Bees Algorithm (BA)** to bare mathematical operators and braid it with **ACO** and **Verge** so that the combined solver strictly dominates both pure ACO, pure Bees Algorithm, and baseline Verge on hard mathematical obstruction/certificate search problems — with formal mathematical guarantees AND honest empirical falsification of any non-contributing component!

### 1. Bare-Operator Mathematical Analysis of the Bees Algorithm x ACO x Verge
Analyze and formalize the exact structural complementarity:
- **ACO bare operators (component/edge-level memory):**
  - Convex mirror ascent on the probability simplex (Hyper-Cube Framework HCF / MMAS clamped pheromone `tau in [tau_min, tau_max]`)
  - Local evaporation (`ACS` step-level repulsion for intra-iteration path diversity)
  - Physarum / electrical-flow conductance update on search-graph edges
- **Bees Algorithm bare operators (site/basin-level multi-scale budget allocation):**
  - **Waggle-dance discrete compute allocation:** select `m` promising basins (`e` elite sites receiving `nep` local foragers each, `m - e` non-elite selected sites receiving `nsp` local foragers each) + `ns - m` uniform global scouts (`explore` vs `exploit` explicitly partitioned across multiple simultaneous basins!)
  - **Adaptive neighbourhood trust-region shrinking:** `ngh_i(t+1) = alpha * ngh_i(t)` (`0 < alpha < 1`) whenever basin `i` improves or refines — turning discrete/continuous local search into a sharp multi-scale zoom around exact certificate manifolds!
  - **Hard Site Abandonment (`stlim` stagnation limit):** when a site `i` fails to improve for `stlim` cycles, archive its basin signature (tabu/repulsion kernel or anti-pheromone deposit!), abandon the site, and redeploy a global scout — mathematically breaking the classic **pheromone lock-in / premature convergence obstruction** of pure ACO AND preventing wasteful refinement of dead/infeasible local minima!
- **Verge Exact-Oracle Coupling (Zero Soundness Loss!):**
  - Exact rational `LDL^T` / `M13` RREF / symmetry-quotient (`M2+M3`) certificate evaluator acts as an **exact zero-false-positive feasibility & residual oracle** driving BOTH:
    1. **Bees basin fitness + exact stagnation signal** (e.g., RREF nullity/rank defect or `LDL^T` negative-pivot count tells a site *immediately* when a support/basis is algebraically dead -> fast `stlim` site abandonment!), AND
    2. **ACO component pheromone + anti-pheromone** (updating weights on basis elements/pivots/edges/hypergraph supports that actually reduce exact rational algebraic defect!).
  - **Prove at least 2 exact mathematical theorems** (and verify them in exact `int`/`Fraction` arithmetic!):
    - **Theorem 1 (Soundness & Zero-Relaxation Invariance):** Any certificate returned by `Verge-BeeACO` satisfies the exact same `LDL^T` / RREF / `DI-1` soundness invariants as deterministic Verge (`0` heuristic leakage into the certified proof object).
    - **Theorem 2 (Exact Basin-Escape Separation Theorem):** Construct an explicit, exact rational Markov-chain / deceptive-trap family (e.g. a parameterized deceptive 2-basin or `k`-basin combinatorial/SOS-support landscape with a wide shallow trap and a narrow exact-zero certificate basin) and prove analytically (with exact rational hitting-time / stationary-mass calculations!) that:
      - Pure ACO without site abandonment suffers exponential lock-in time `Omega(exp(c * n))` in the deceptive basin,
      - Pure Bees Algorithm without component-level pheromone memory suffers exponential factorized-support discovery time `Omega(c^n)` when the winning support decomposes into separable sub-blocks,
      - Combined **Verge-BeeACO** (component-level HCF pheromone + basin-level adaptive neighbourhood shrinking + `stlim` site abandonment + exact defect oracle) solves BOTH regimes in polynomial expected evaluations!

### 2. Prototype (`verge_bees_aco_proto.py`) & Controlled 20-Seed Holm-Bonferroni Ablation Benchmark (`bench_verge_bees_aco.py`)
Build a clean, self-contained, zero-external-dependency Python 3 implementation (`int`/`Fraction` for all exact oracle checks; deterministic seeded RNG) under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/`:
- **`verge_bees_aco_proto.py`** (must include `--self-test` verifying Theorem 1, Theorem 2 exact rational separation checks, and tamper tests — ZERO bare `assert`s; `raise RuntimeError(...)` on failure).
- **`bench_verge_bees_aco.py`**:
  - Run a **20-seed controlled, equal-evaluation-budget benchmark** across **4 concrete mathematical obstruction suites** grounded in Verge / extremal math:
    1. **Suite A — Exact Rational SOS/PSD Support & Rounding Search:** find a minimal-support nonnegative/PSD rational certificate hitting exact zero slack on a deceptive constrained polynomial/flag-like system.
    2. **Suite B — RREF Linear-Dependency / Syzygy Pivot Discovery (`M13`-style):** discover sparse exact rational nullspace/syzygy combinations over a high-dimensional redundant basis with deceptive dense near-solutions.
    3. **Suite C — Symmetry-Quotient Deceptive Multi-Basin Combinatorial Graph/Flip-Graph Search:** escape wide suboptimal basins to find exact low-rank / extremal combinatorial witnesses.
    4. **Suite D — Matched Scrambled-Oracle Null Control:** verify no spurious signal / overfitting on a randomized null landscape AND check **destructive interference** (does any ACO + Bees combination perform *worse* than either alone?).
  - Compare **9 solvers** under the EXACT SAME evaluation budget per seed:
    1. `random_uniform` (null baseline)
    2. `verge_greedy_local` (baseline deterministic/hill-climb Verge)
    3. `aco_mmas_hcf` (pure ACO HCF/MMAS)
    4. `aco_physarum` (Physarum electrical-flow conductance)
    5. `bees_canonical` (pure Bees Algorithm: `e, m, nep, nsp, ngh_shrink, stlim`)
    6. `bees_no_abandon` (ablation: Bees WITHOUT `stlim` site abandonment)
    7. `bees_no_shrink` (ablation: Bees WITHOUT adaptive neighbourhood shrinking)
    8. `verge_bee_aco_full` (braided ACO + Bees + Verge exact defect oracle + anti-pheromone on abandoned sites)
    9. `verge_bee_aco_no_antipher` (ablation: braided WITHOUT anti-pheromone on site abandonment)
  - Compute exact **paired permutation / Wilcoxon-style p-values with Holm-Bonferroni correction (`m/(B+1)`)** across all 20 seeds, effect sizes, wall-clock cost, and **explicitly tag every component `SURVIVES_HOLM` or `DECORATIVE_KILL` or `DESTRUCTIVE_INTERFERENCE`**!
  - Verify all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) produce bit-identical stdout SHA-256 on `verge_bees_aco_proto.py --self-test`!

### 3. Deliverables (Strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi285_bees_verge_metaheuristic/`)
- `verge_bees_aco_proto.py`
- `bench_verge_bees_aco.py`
- `BENCH_RESULTS_LPI285.json`
- `THEORY_AND_REPORT_LPI285_BEES_VERGE.md` (exact bare-operator table, Theorems 1–2 proofs, 20-seed Holm-corrected ablation table, component survival/kill verdicts, and explicit structural hooks for the downstream Neon convergence synthesis!)
- `RECEIPT_LPI285_BEES.md` (**strictly <= 30 lines**: Verdict, Theorems 1–2 exact check counts, 9-solver summary across Suites A–D, Holm-surviving vs killed components, destructive-interference status, proto & bench SHA-256, 3-mode R4 stdout SHA-256).
