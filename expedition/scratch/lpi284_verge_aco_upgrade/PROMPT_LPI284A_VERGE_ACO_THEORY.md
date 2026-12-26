# LPI-284A: Mathematical Theory & Upgrade Blueprint for `Verge-ACO` (Obstruction-Dual Kirchhoff-Conductance Ant-Flow Engine for `Foundation-0/verge`)

## Primary Codebase to Inspect
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/verge/` directly:
- `README.md`
- `verge/exact.py`, `verge/lakatos.py`, `verge/ef_compression.py`, `verge/reverse_math.py`, `verge/lean_axiom_auditor.py`, `verge/cli.py`
- `verge_phys_v2/{discovery.py, certificates.py, compiler.py, r5.py}`

## Exact Scientific Objective (Stage A->B Bare-Operator Braiding, Zero Smuggling)
Strip classical Ant Colony Optimization (AS, ACS local evaporation, MMAS clamping, Hyper-Cube Framework HCF convex mirror ascent, Best-Worst / Anti-Pheromone, and Physarum electrical-flow dynamics) down to their **bare mathematical operators**, and braid them with `Foundation-0/verge`'s exact Lakatosian prover/refuter loop (`LDL^T`, `M13` RREF subspace tightening, `M2+M3` symmetry quotient & EF DAG compression, `DI-1` axiom-inflation guard, `M9` Lean 4 kernel auditor) to design a mathematically rigorous upgrade (**`Verge-ACO`**) that is provably stronger than either vanilla Verge or vanilla ACO alone.

### Required Derivations & Proofs
1. **Structural Diagnosis of Both Failure Modes:**
   - Precisely characterize why single-trajectory `Foundation-0/verge` stalls on branching mathematical obstructions (greedy RREF cut commitment, isomorphic dead-end revisiting, multi-metric `M2/M3/DI-1` trade-offs) AND why vanilla ACO fails on mathematical proof/obstruction search (zero scalar gradient on flat failure plateaus, edge-local pheromone forgetting quotient symmetry, premature rank-1 hub collapse, lack of exact soundness certificates).
2. **Exact Mathematical Formulation of `Verge-ACO` (4 Braided Operators):**
   - **(O1) Dual-Channel Quotient Pheromone (`tau^+ / tau^-`):** HCF/MMAS mirror ascent on verified progress paired with **quotient-class negative pheromone (`tau^-`)** deposited across the ENTIRE `M2` symmetry/obstruction equivalence class whenever `LDL^T` produces a primitive refutation `v^T M v < 0` or `DI-1` rejects an axiom inflation.
   - **(O2) Kirchhoff / Schur-Complement Effective-Conductance Routing:** Interpret edge conductance `g_e = f(tau^+_e, tau^-_e)` in the search-graph Laplacian `L = D - G`, using exact Schur complement `Lambda = L_BB - L_BI L_II^{-1} L_IB` and effective-resistance leverage `g_e * R_eff(e)` (with ACS local evaporation) to preserve laminar flow conservation and prevent hub-trapping / premature rank-1 collapse.
   - **(O3) Multi-Basis Pareto Colony Tensor + `DI-1` Destructive-Interference Splitter:** Vector pheromone across orthogonal Verge metrics (feasibility/inertia drop, EF DAG compression `M3`, axiom minimality `DI-1`) spawning bridge colonies on destructive interference.
   - **(O4) Exact Dual-Oracle Visibility (`eta_e`):** Derive exact heuristic visibility directly from `LDL^T` negative-pivot residuals, Farkas dual slacks, and Schur-pivot conditioning — with a **strict soundness firewall** (pheromone guides search only; every terminal certificate still passes exact-`Q` `LDL^T` + `DI-1` + Lean `M9`).
3. **At Least Two Exact Theorems + Exact-`Z`/`Q` Verification Script (`verify_verge_aco_theory.py`):**
   - Prove cleanly:
     - **Theorem 1 (Exact Escape-Time / Obstruction-Avoidance Separation):** Construct an explicit, natural family of branching Lakatosian/DAG obstruction graphs with symmetry-quotient dead-end traps and flat failure plateaus where (i) greedy single-path Verge and (ii) scalar edge-local ACO suffer provable exponential or super-linear hit-time blowup, whereas quotient-repulsion + Kirchhoff-conductance `Verge-ACO` achieves strictly superior certified escape bounds (compute exact rational hitting-time / transition-matrix ratios over `Q`!).
     - **Theorem 2 (Exact Soundness & Bounded-Stagnation / Mirror-Ascent Lyapunov Property):** Prove exact soundness invariance (`Verge-ACO` never accepts an uncertified witness) plus exact HCF/MMAS simplex/conductance invariance (strict positivity of escape probability across high-leverage cut edges under clamping `[tau_min, tau_max]` and Kirchhoff conservation).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/verify_verge_aco_theory.py` using ONLY exact arithmetic (`int`, `fractions.Fraction`), ZERO bare `assert`s (`raise RuntimeError(...)` on failure), verifying every theorem, exact transition/hitting-time matrix, Schur complement identity, and negative control across multiple sizes. Must pass all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with bit-identical stdout SHA-256.
4. **Upgrade Blueprint for `Foundation-0/verge`:**
   - Specify exact clean module interfaces (`verge/aco_flow.py`, hook points into `verge/lakatos.py`, `verge/ef_compression.py`, `verge/cli.py`, and `lean/` theorem targets) without modifying the git repo yet.

## Deliverables (Strictly Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi284_verge_aco_upgrade/`)
- `THEORY_VERGE_ACO_ASTRA.md` (full derivation, proofs, exact equations, honest failure modes/nulls, and `Foundation-0/verge` API upgrade blueprint)
- `verify_verge_aco_theory.py` (exact-`Z`/`Q`, 3-mode R4 verified)
- `RECEIPT_LPI284A_THEORY.md` (**strictly <= 35 lines**: Verdict, theorems proved, exact check counts, verifier SHA-256, 3-mode R4 stdout SHA-256, and sharp falsifiable predictions for the empirical ablation suite).
