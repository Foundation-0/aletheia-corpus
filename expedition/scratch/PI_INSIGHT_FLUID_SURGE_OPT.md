# PI Insight Capture (SOP-12): Fluid-Surge Path Optimization (Darcy, Physarum Erosion, p-Laplacian, & Back-Pressure)

- **Captured:** 2026-12-01T15:56-06:00
- **Source:** PI inquiry on emulating chaotic fluid surges that innately concentrate along efficient paths without wasting effort on inefficient vectors.
- **Target Integration:** Fold into `Track S256 / EXP-Q123` (as **Arm D: Physarum Adaptive-Conductance & Back-Pressure Surge**) and `cartography/EXPERIMENTATION_QUEUE.md` + `verification/AUDIT_LOG.md` immediately after active `task-34478` releases those ledgers (zero concurrent-write race).

## 1. Exact Mathematical Taxonomy (Law-5 Anti-Smuggling)
A physical fluid surge does not follow one law; it spans 4 distinct exact operators with sharply different optimization objectives:

1. **Static Linear Darcy / Poiseuille Flow (`p = 2`):**
   - $q_e = G_e(p_u - p_v)$, $G_e \propto r_e^4 / L_e$, $Bq = s$.
   - Minimizes quadratic dissipation $\frac{1}{2}\sum_e q_e^2 / G_e$ (Helmholtz-Thomson theorem).
   - **Dead-end property:** Zero steady flow ($q_e = 0$) in dead-end trees (pressure equilibrates at sound speed $c_s$).
   - **Limitation:** Splits flux across *all* open parallel paths in proportion to $G_e$; does NOT eliminate suboptimal open paths.

2. **Adaptive Hydraulic Erosion / *Physarum polycephalum* Dynamics (`p -> 1+`):**
   - $dG_e/dt = f(|q_e|) - \gamma G_e$ with $q = G B^\top (B G B^\top)^{-1} s$ (Tero-Kobayashi-Nakagaki 2007; Bonifaci-Mehlhorn-Varma 2012; Straszak-Vishnoi 2016).
   - Exact theorem: For $f(|q_e|) = |q_e|$, this is iteratively reweighted least squares (IRLS) converging globally to the **$\ell_1$ shortest-path / positive Linear Program optimum** $\min \{ c^\top x : Ax = b, x \ge 0 \}$.
   - **Key Property:** Suboptimal parallel channels decay exponentially ($G_e \to 0$); 100% of surge flux concentrates onto the optimal path(s) with zero global path enumeration.

3. **Nonlinear $p$-Laplacian / Wavefront Back-Pressure / Optimal Transport:**
   - Minimizing $\sum_e R_e |q_e|^p$ sweeps continuously across regimes:
     - $p \to 1^+$: **Sparsification** (Physarum single best path).
     - $p = 2$: **Harmonic / Effective Resistance** (smooth parallel aggregation).
     - $p = 3$ (Darcy-Weisbach turbulent drag) to $p \to \infty$: **Minimax load balancing** (chokes congested channels, reroutes surges around bottlenecks).
   - **Transient Acoustic Back-Pressure:** Reflected pressure waves ($c_s \gg v_{\mathrm{fluid}}$) at dead ends raise upstream junction potential before mass wastes energy entering blocked branches.
   - **Continuum Geodesic:** Benamou-Brenier / Wasserstein-2 optimal transport ($\min \int \frac{1}{2}\rho |v|^2 dx dt$ s.t. $\partial_t \rho + \nabla \cdot (\rho v) = 0$).

4. **Honest Law-5 Obstruction (Why Pure Fluids != NP-Complete Oracle):**
   - Fluid mass conservation natively encodes **OR-choices** (parallel paths) and **convex LP flows**, NOT non-local **AND-couplings** (shared boolean variables across distant clauses or dependent Lean proof subgoals).
   - Coupling Physarum adaptive conductance ($dG_e/dt$) + reflected back-pressure with **AND-series hypergraph potential drops** (and/or `SOLG` bidirectional gates) bridges fluid pruning to formal proof/constraint search without smuggling claims about P=NP.

## 2. Falsifiable Experiment Design (`EXP-Q123 Arm D` — Ready to Lock Post-Prereg)
- **Testbeds:**
  1. Chaotic weighted porous/maze graphs ($V = 100..2000$, dead-end fraction `40%..80%`, multi-bottleneck bridges): compare total wasted work (edge evaluations / flux in dead or suboptimal branches) across Static Darcy (`p=2`), Turbulent (`p=3`), Discrete Physarum Erosion (`p -> 1+`), Back-Pressure Wavefront, vs BFS & Dijkstra (`B0`/`B1`).
  2. Exact-$\mathbb{Q}$ / AVX2-C11 (`EXP-Q124`) Physarum LP solver vs simplex/IRLS baseline on positive sparse LPs.
  3. **Lean 4 Proof-Search Integration (`M5` + Physarum Back-Pressure):** Dynamic tactic-channel conductances updated on every `lake env lean` failure (back-pressure reflection $R_e \uparrow$) vs goal-reduction (`M5` $\hat{\Phi}$ drop $\implies G_e \uparrow$), measuring kernel calls saved on held-out `M5` test theorems vs static BFS & static `M5`.
- **R5 Negative Controls:** Disconnected graphs (must detect zero flux / infeasibility, never hallucinate path), zero-erosion limit ($\gamma = 0$), adversarial trap corridor (wide entrance -> dead end) testing whether reflected back-pressure prunes before full traversal.
- **Kill-Gates:** `KG-D1` exact conservation $|Bq - s|_\infty < 10^{-10}$ (or exact `0` in $\mathbb{Q}$); `KG-D2` Physarum recovers exact Dijkstra/LP optimum within `1e-6` on 100% of connected benchmark graphs; `KG-D3` dead-branch wasted flux strictly `< 5%` of total effort after convergence; `KG-D4` Lean proof-search Arm D saves `>= 15%` kernel calls vs static greedy baseline (or honestly records `NULL_RESULT` if static `M5` suffices).
- **Law-4 Novelty Tag:** `N0` (classical physics/algorithms: Thomson 1848, Poiseuille 1840, Benamou-Brenier 2000, Tero et al. 2007, Bonifaci et al. 2012, Straszak & Vishnoi 2016) — potential `N1` only if AND-OR Physarum back-pressure + `M5` provably lowers real Lean 4 kernel calls on held-out pure-`Init` theorems under blinded verification.
