# PREREG — `EXP-Q123` / `Track S256`

**Title:** Physical Path of Least Resistance — Pure-`Init` Lean 4 Effective Resistance, Silicon Bidirectional `SOLG`, & Fluid-Surge (`Physarum`) Proof Routing
**Status:** `PREREG_LOCKED` (pre-execution; append-only ledger pin in `verification/AUDIT_LOG.md`)
**Date:** 2026-12-01 · **Author:** `qwen-code` (single autonomous agent, CPU-only)
**Schema:** `aletheia.turn0_interpose.v1` · **Law-5 guard:** `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`
**Interpose pin:** `track-s256-resistance-solg-lean/INTERPOSE_Q123.json` (`11,202 B`; `pillars_hit 4/7`, `rag_available true`) — full SHA-256 recorded in the `PREREG-Q123-Q124-LOCKED` audit row.
**Arm D source:** `scratch/PI_INSIGHT_FLUID_SURGE_OPT.md` (SOP-12 PI insight, captured 2026-12-01T15:56-06:00).

---

## Arm A — `S256_Resistance.lean` (Pure-`Init` Lean 4 Effective Resistance)

Exact **scaled-`Nat`/rational** Series-Parallel Effective Resistance on finite **AND-OR proof trees/DAGs**. Representation: resistance as a normalized `Nat` numerator/denominator pair (common scaling to avoid overflow), **ZERO `Float`, ZERO `Mathlib`, ZERO `sorry`**.

- **AND = series:** `R_and = Σ_i R_i`.
- **OR = parallel (harmonic conductance):** `1/R_or = Σ_i 1/R_i`, i.e. `R_or = (Σ_i G_i)^{-1}` with `G_i = 1/R_i`.

**Theorems to prove (all kernel-checked):**
1. **Thomson–Rayleigh monotonicity:** shorting/contracting an edge never increases effective resistance; cutting an edge never decreases it.
2. **Parallel dominance:** `R_or <= min_i R_i`.
3. **Series additivity:** `R_and = Σ_i R_i` (exact, scaled-`Nat`).
4. **Strict discrete Lyapunov descent:** the Dirichlet/Thomson potential `Φ` strictly decreases along each relaxation step on a finite AND-OR DAG (terminating descent, no float).

**Axiom gate:** live `#print axioms` for every theorem must be **strictly `Init`-only** — output ⊆ `{propext, Classical.choice, Quot.sound}` (Lean 4 core), **zero `sorryAx`, zero `Mathlib` imports**. Compilation reproduced `3×` byte-identical.

## Arm B — `OptiFab` Silicon `SOLG` ODE + CMOS Mismatch Stress Test

Clean-room **bidirectional Self-Organizing Logic Gates** (`AND`/`OR`/`XOR`/3-SAT) as a continuous-time ODE relaxation, under **`0%`, `5%`, `10%`, `20%` CMOS conductance mismatch** + **thermal noise `sigma_th`**.

- **Head-to-head baselines:** `B0` random walk, `B1` WalkSAT, `B2` DPLL unit-propagation.
- **Instances:** planted & random **3-SAT**, `N = 10..50`, clause density **`alpha = 4.26`**.
- **Logged:** solve rate, **chaos/mismatch cliff** (solve-rate collapse vs mismatch/`sigma_th`), and **Q124-calibrated energy-delay product** (`EDP = (J/op) × latency`, using `EXP-Q124` roofline/`eta_hw` constants; `NULL_RAPL` fallback honored).

## Arm C — Series-Parallel Resistance Prover on Real Lean 4 Theorems

Wire **M5 `aletheia-lean-triage`** (`0.39 ms` `Phi_hat`, INT8 `0.347750 MiB`, read-only consumer — **no retrain, no weight edits**) into **AND-OR effective-resistance branch ranking**, with a **real `lake env lean` kernel oracle**.

- **KG-0 (supremacy):** the neural heuristic **NEVER bypasses the Lean kernel** — every accepted proof is kernel-checked; `0` false accepts.
- **Evaluation:** held-out **M5 test theorems** vs `B0` BFS, `B1` syntax-length, `B2` greedy M5. Metric: kernel calls / wall-time to first kernel-accepted proof.

## Arm D — Fluid-Surge / *Physarum* Adaptive-Conductance & Back-Pressure (PI Insight SOP-12)

From `scratch/PI_INSIGHT_FLUID_SURGE_OPT.md`. Four distinct exact operators compared (Law-5 anti-smuggling taxonomy):

1. **Static Linear Darcy / Poiseuille (`p = 2`):** `q_e = G_e (p_u - p_v)`, `Bq = s`; minimizes quadratic dissipation `½ Σ q_e²/G_e` (Helmholtz–Thomson). Zero steady flow in dead-end trees; splits flux across *all* open parallel paths (does not eliminate suboptimal ones).
2. **Discrete *Physarum* Erosion (`p -> 1+`, IRLS):** `dG_e/dt = |q_e| - gamma·G_e`, `q = G Bᵀ (B G Bᵀ)^{-1} s` (Tero 2007; Bonifaci 2012; Straszak–Vishnoi 2016). Globally converges to the **`ℓ1` shortest-path / positive-LP optimum**; suboptimal channels decay `G_e -> 0`.
3. **Turbulent (`p = 3`, Darcy–Weisbach) → minimax:** `min Σ R_e |q_e|^p` sweeps sparsification (`p→1+`) → harmonic resistance (`p=2`) → minimax load balancing (`p≥3`).
4. **Reflected Acoustic Back-Pressure:** reflected pressure waves (`c_s ≫ v_fluid`) at dead ends raise upstream junction potential *before* mass wastes energy entering blocked branches. Continuum geodesic reference: **Benamou–Brenier / Wasserstein-2** optimal transport.

**Testbeds:**
- Chaotic weighted porous/maze graphs (`V = 100..2000`, **dead-end fraction `40%..80%`**, multi-bottleneck bridges): wasted work (edge evaluations / flux in dead or suboptimal branches) across Darcy `p=2`, Turbulent `p=3`, Physarum `p→1+`, Back-Pressure Wavefront, vs `B0` BFS / `B1` Dijkstra.
- **Exact-`Q` / AVX2-C11** (reusing `EXP-Q124` P3/P5 kernels) Physarum LP solver vs simplex/IRLS baseline on **positive sparse LPs**.
- **Dynamic tactic-channel erosion inside Arm C:** conductances updated on every `lake env lean` failure (back-pressure `R_e ↑`) vs goal-reduction (M5 `Phi_hat` drop ⇒ `G_e ↑`); measure kernel calls saved on held-out M5 test theorems vs static BFS & static M5.

**Law-5 obstruction (explicit):** fluid mass conservation natively encodes **OR-choices (parallel paths) and convex LP flows**, **NOT non-local AND-couplings** (shared boolean variables across distant clauses / dependent Lean subgoals). Bridging to formal proof/constraint search requires **AND-series hypergraph potential drops** and/or **`SOLG` bidirectional gates** — no P=NP claim is smuggled.

## R5 Negative / Adversarial Controls (all arms)

- **Scrambled weights:** M5 weight-shuffle null must collapse Arm C/D ranking to baseline (no spurious heuristic gain).
- **Sign-flipped conductance:** must break monotonicity / be detected (Arm A theorem guard + Arm B/D solver rejects negative `G`).
- **UNSAT planted contradictions:** **`0%` false-SAT** across every mismatch level (Arm B) — fail-closed.
- **Disconnected graph zero-flux detection:** Arm D must detect infeasibility / zero flux, **never hallucinate a path**; zero-erosion limit `gamma = 0`; adversarial trap corridor (wide entrance → dead end) tests whether reflected back-pressure prunes before full traversal.

## Kill-Gates

- **KG-0 (kernel supremacy):** neural heuristic never bypasses `lake env lean`; `0` false accepts; Arm A `#print axioms` `Init`-only, zero `sorry`/`Float`/`Mathlib`.
- **KG-1 (Arm A determinism):** theorems compile `3×` byte-identical; axiom audit PASS.
- **KG-2 (Arm B honesty):** UNSAT planted contradictions `0%` false-SAT at all mismatch levels; chaos/mismatch cliff logged honestly (no cherry-picking).
- **KG-3 (hygiene + sanitizers):** `3× -I` parity; C11/AVX2 kernels **ASan + UBSan `stderr == ""`**; **`WEIGHTS=0` / `ELF=0` in `expedition/`** — binaries staged only under `$HOME/hf-releases/s256-resistance-solg-lean/`.
- **KG-4 (governance):** `audit-check --safety-scan` PASS; `SHA256SUMS` all OK; all R5 controls behave as specified.

**Arm D kill-gates (exact from insight):**
- **KG-D1:** exact conservation `|Bq - s|_∞ < 1e-10` (or exact `0` in `Q`).
- **KG-D2:** Physarum recovers exact Dijkstra/LP optimum within `1e-6` on **100%** of connected benchmark graphs.
- **KG-D3:** dead-branch wasted flux strictly **`< 5%`** of total effort after convergence.
- **KG-D4:** Lean proof-search Arm D saves **`>= 15%`** kernel calls vs static greedy baseline — **or honestly records `NULL_RESULT`** if static M5 suffices.

## Law-4 Novelty Baseline (`N0`)

Prior art: **Thomson (1848)**, **Poiseuille (1840)**, **Doyle & Snell (1984)** (random walks / electric networks), **Benamou–Brenier (2000)**, **Tero et al. (2007)**, **Bonifaci et al. (2012)**, **Traversa & Di Ventra (2015/2017)** (SOLG / memcomputing), **Straszak & Vishnoi (2016)** (Physarum IRLS/LP). Tag **`N0`** default; **`N1`** only if AND-OR Physarum back-pressure + M5 *provably* lowers real Lean 4 kernel calls on held-out pure-`Init` theorems under blinded verification.

## SOP-19 Interpose Transfer/Obstruction Table (exact from `INTERPOSE_Q123.json`)

`law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION` · `pillars_hit = 4/7` · `rag_available = true`.

| Pillar | Score | Hit | Matched primitives (terms ×count) | Required action | Repos | Transfer / Obstruction verdict |
|---|---|---|---|---|---|---|
| `pure_math_formal` | 4 | ✓ | `spectral_inertia_duality` (harmonic, laplacian ×2); `formal_lean_certificate` (certificate ×1); `symbolic_analytic_verification` (differential equation ×1) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | Foundation-0/math0, quotient-lp-bounds, point-charges, incentre-lattices; S105/S161 | **TRANSFER** — graph-Laplacian/harmonic quadratic form = effective resistance (Arm A); pure-`Init` Lean certificate operator reused. |
| `physical_engineering` | 3 | ✓ | `physical_mechanics_field` (equilibrium, thermal ×2); `stochastic_diffusion_landscape_control` (langevin ×1) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | aska-physical/optifab, Foundation-0/point-charges; S153 | **TRANSFER** — SOLG ODE equilibrium + thermal noise (Arm B) = OptiFab field operator; Langevin = mismatch stress. |
| `architecture_silicon` | 1 | ✓ | `fast_transform_fourier_hadamard` (kernel ×1) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | Moissanite-Labs/holosphere, silikernels, holoemit, silisense | **TRANSFER (partial)** — AVX2 kernel (Q124 P2/P5) reused; **obstruction:** no Hadamard transform needed for resistance. |
| `bio_connectome` | 1 | ✓ | `physiological_biosignal_dynamics` (continuous-time ×1) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | S102 MaleCNS, S162, S20c, cave-expedition | **TRANSFER (weak)** — Physarum continuous-time dynamics (Arm D) shares operator class; no connectome claim. |
| `historical_heritage` | 0 | ✗ | — | `CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE` | Foundation-0/bayt-al-hikma; S89-S92/S150/S162 | **N/A confirmed.** |
| `optimization_quantization` | 0 | ✗ | — | `CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE` | Moissanite-Labs/siliquant, weft; S20b/S73/S86/S163 | **N/A** — M5 weights consumed read-only, not re-quantized. |
| `verification_swarm` | 0 | ✗ | — | `CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE` | Foundation-0/aletheia; S160; CS-08/09/12/26/27/28 | **N/A for operator transfer** — governance harness still reused procedurally (KG-3/KG-4). |

**RAG hits (top 6, all `gate_status = EXACT_OPERATOR_VERIFIED`):**

| Node | PPR score | RRF score |
|---|---|---|
| `repo:Moissanite-Labs/siliquant` | 6983/1000000 | 119/621 |
| `repo:Foundation-0/gfq-codes` | 5289/1000000 | 127/744 |
| `track:track-s216-had16-avx512-rht` | 4767/1000000 | 35/216 |
| `track:track-s19b-torus-content-weaving` | 3479/1000000 | 4/35 |
| `track:track-s148-aletheion-hyperspheric-exoskeleton` | 2891/1000000 | 4/39 |
| `track:track-s138-heritage-fractals-interposition` | 2601/1000000 | 2/21 |

(Also present: `track-s97-recursive-weight-space-hill-climb` 2491/1000000 · 4/43; `track-s177-aletheia-flow-stage1` 2469/1000000 · 1/11.)

## Deliverables & Paths

- Lean source `S256_Resistance.lean` + solver source + frozen JSON receipts: `track-s256-resistance-solg-lean/`.
- Compiled binaries / `.so`: **`$HOME/hf-releases/s256-resistance-solg-lean/`** only (`WEIGHTS=0`/`ELF=0` in `expedition/`).
- M5 weights consumed read-only from `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/` (no edits; `track-s254-aletheia-micromodels/` untouched).
- Receipts in `scratch/`; audit row in `verification/AUDIT_LOG.md`; queue row in `cartography/EXPERIMENTATION_QUEUE.md`.
- Cross-track contract: consumes `EXP-Q124` calibrated `J/op`/`eta_hw` + P3/P5 exact-Q/AVX2 kernels for Arm B EDP and Arm D LP solver.
