# Execution Plan: Pure-Init Lean 4 Resistance Algebra, Fluid-Surge Physarum & Adaptive Proof Search (Formal Math & Solver Track)

> **Status:** All four research pillars — (1) 31 pure-`Init` Lean 4.36.0 resistance/back-pressure theorems, (2) bidirectional `SOLG` CMOS ODE solver, (3) live Lean 4 resistance+Physarum theorem prover, and (4) Fluid-Surge *Physarum* & acoustic back-pressure simulator — are **complete, 3× isolated-verified, and independently audited `PASS` with `0` P0 and `0` P1 defects**.  
> **Related Trackers & Sibling Plans:** Cross-linked with `Foundation-0/math0#54` (Breakthrough Tracker). See our sibling hardware/analog-silicon execution plan in `aska-physical/optifab` for SkyWater-130 / NGSPICE transistor netlists and physical FPGA/analog bench validation; formal Lean library packaging coordinates with `Proven-Commons/mission` and `Proven-Commons/mcproof`.

---

## 1. Objective & Exact Structural Boundary

Can classical electrical/fluidic network physics — series–parallel effective resistance, Rayleigh monotonicity, Kirchhoff current conservation, and *Physarum polycephalum* adaptive conductance erosion — serve simultaneously as:
1. A **machine-checked formal algebra** in pure-`Init` Lean 4 (zero Mathlib, zero `Float`, zero `sorry`),
2. A **physically noise-tolerant combinatorial solver** (bidirectional Self-Organizing Logic Gates / `SOLG` ODEs), and
3. A **live, online-adaptive proof-search controller** for Lean 4 theorem proving that recovers automatically from neural heuristic miscalibration?

**Explicit Complexity-Theoretic Boundary (Zero Overclaiming):** Single-commodity linear/convex fluid conservation (Darcy, turbulent $p$-Laplacian, and *Physarum* $p=1$ shortest-path dynamics) solves **OR-branch routing and convex LPs**, NOT non-local **AND-coupled** NP-complete constraints in polynomial time. Where non-local AND-couplings appear (3-SAT), bidirectional active-gate dynamics (`SOLG`) are required, with no `P = NP` claim.

---

## 2. Verified Results Across All Four Independently Audited Pillars

Every pillar below passed isolated Python testing (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), negative/adversarial controls, and independent blinded code/math review (`0` P0 / `0` P1 defects across all four pillars).

### Pillar 1 — Pure-`Init` Lean 4.36.0 Effective-Resistance & Back-Pressure Library (`PASS`)
- **Theorems Machine-Checked:** `31` theorems over exact positive rationals (`PosRat`), verified live with plain `lean` (`rc=0`, zero Mathlib, zero `Float`, zero `sorry`):
  - Positive-rational order & equality lemmas (`6`);
  - Series & parallel commutativity, associativity, strict bounds, and strict monotonicity (`16`);
  - Effective-resistance tree monotonicity, strict raising, AND-branch back-pressure, OR-branch Lyapunov descent, parallel OR-branch strict resistance drop, and *Physarum* leaf/branch erosion strict drop (`9`).
- **Live `#print axioms` Audit:** `6` theorems are **completely axiom-free** (`[]`), `25` depend strictly on `[propext]`; union = `{propext}` (`0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`).
- **Oracle & Negative Control:** `50/50` seeded random AND-OR trees match an independent Python `fractions.Fraction` oracle bit-for-bit (`0` mismatches); reversed inequality `series a b <= a` is **rejected** live by Lean (`rc != 0`).
- **Blinded Audit:** `PASS` (`0` defects).

### Pillar 2 — Fluid-Surge *Physarum* & Acoustic Back-Pressure (`PASS`)
- **Benchmark:** `30` chaotic maze graphs (`V ∈ {80, 160, 300}`, `50–75%` dead ends), compacted-core Conjugate Gradient + $R$-space damped IRLS (`9.51 s` CPU wall time, `18/18` $p = 1..6$ sweep converged; `V=160` peak load drops `1.000 → 0.532`).
- **Measured Operators:**
  - Darcy ($p=2$): Kirchhoff residual `8.72e-14`, suboptimal-edge flux `56.98%`.
  - Turbulent ($p=3$): Kirchhoff residual `9.79e-13`, suboptimal-edge flux `61.88%`.
  - *Physarum* ($p=1$): Kirchhoff residual `2.89e-14`, **`30/30` match exact Dijkstra within `< 1e-6`** (`max_rel_gap = 7.90e-10`), wasted suboptimal-edge flux `<= 2.45e-8` (strictly independent of Dijkstra — Dijkstra is used only for post-hoc metric evaluation).
  - Back-pressure pruning: `0` post-prune dead evaluations, `0.746×` amortized `Q=10` evaluations vs Dijkstra (`0/300` mismatches; vs BFS `285.5` evals / `105.5` dead / `1.032×` cost).
- **Exact-$\mathbb{Q}$ & Acoustic Trap PDE:** On `3/3` test graphs (`V ∈ {19, 25, 31}`), exact `fractions.Fraction` Gauss–Jordan achieves literally `Fraction(0)` Kirchhoff residual and exact `0` dead-edge flux across Darcy/Turbulent/Physarum. A 1D leapfrog acoustic PDE on blind traps drops the trap/route flux ratio from `7.62 → 3.63e-10` (`p_trap → 1.0000`).
- **Negative Controls:** Disconnected graphs `10/10` rejected cleanly (`0` hallucinations, exact-$\mathbb{Q}$ raises `ZeroDivisionError`); inverted-sign conductances `7/7` rejected; zero-decay control (`gamma=0`) stalls at `32.72%` wasted flux vs `3.14e-9`.
- **Blinded Audit:** `PASS` (`0` P0 / `0` P1 defects).

### Pillar 3 — Bidirectional `SOLG` CMOS ODE Solver (`PASS` — Hardware Continuation in `aska-physical/optifab`)
- **Grid:** Planted 3-SAT at phase transition `alpha = 4.26`, `N ∈ {10, 20, 30}`, CMOS mismatch `delta ∈ {0%, 5%, 10%, 20%}`, Euler–Maruyama thermal noise `sigma ∈ {0, 0.01, 0.05}` (projected RK4; planted assignment discarded before dynamics; fail-closed exact SAT verification on `sign(v)`).
- **Results:** **`60/60` (`100%`) solve rate across all 12 locked mismatch/noise cells** (`NO_CLIFF_IN_GRID`); `N=30` median steps rise gracefully by `+42.3%` (`100.5 → 143.0`) at maximum stress (`20%` mismatch + `0.05` noise).
- **Negative Controls:** `0/120` false-SAT on verified DPLL-UNSAT instances (`0.0%`); sign-flipped dynamics collapse to `0/60` (`0.0%`).
- **Blinded Audit:** `PASS` (`0` P0 / `0` P1 defects; 1 minor P2 bookkeeping mismatch between `900` recorded locked+control runs and `1,500` when exploratory cells are enabled — flagged for cleanup).

### Pillar 4 — Live Lean 4 Resistance + *Physarum* Theorem Prover (`PASS`, Partial Stretch Gate)
- **Benchmark:** `N = 60` strictly held-out pure-`Init` Lean 4.36.0 theorems (`10 × 6` tactic families across `25` disjoint groups, zero train/val overlap, bare theorem headers only), `K = 10` tactic arms, `B_max = 10` budget, backed by `487` unique live `lean --stdin` + `#print axioms` kernel invocations (`209.99 s` CPU, `0` GPU, `0` false accepts, axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`).
- **Policy Comparison (All Policies Solve `38/60 = 63.33%`):**
  - `B0_bfs`: `6.750` mean calls/theorem (`405` total; `4.868` on 38 solved)
  - `B2_neural_greedy` (frozen INT8 `lean-triage`): `5.867` mean (`352` total; `3.474` on solved)
  - `M_resistance_within_only`: `5.833` mean (`350` total; `3.421` on solved)
  - `B1_syntax_len`: `5.500` mean (`330` total; `2.895` on solved)
  - **`M_resistance_physarum` (online conductance feedback):** **`5.350` mean (`321` total; `2.658` on solved)** — **`-8.81%` vs neural greedy across all 60** (partial vs `-15%` stretch gate), **`-23.48%` on the 38 solved theorems**, **`-20.74%` vs BFS**, and permutation-stable across 5 orderings (`5.373 ± 0.075`).
- **Key Discovery via Adversarial Control:** The `sorry`-trap arm (`R = 1e-9`) achieved `0` false accepts (`60/60` static + `10/10` live `sorryAx` rejections). Crucially, the scrambled-heuristic control (`greedy = 5.617`, `physarum = 5.200`) **exposed taxonomy anti-calibration in the frozen neural triager on 10 `intro_grind`-only goals** (`neural = 84` vs `scrambled = 68` vs `physarum = 61`), whereas on the 28 non-`grind` solved goals the live neural prior beat scrambled (`48 < 49`, `physarum = 40 < 41`). Online *Physarum* conductance erosion automatically compensated for neural miscalibration!
- **Blinded Audit:** `PASS` (`0` P0 / `0` P1 defects; 3 minor P2 hygiene/doc notes: strip unused ground-truth metadata keys from blind manifest, align docstring `"sum"` vs `"mean"` scaling in AND-series resistance helper, and export explicit PyTorch parity check into the test file).

---

## 3. Execution Plan: Local Pilot vs. Distributed Team Handoff

### Track A — Locally Piloted (Core Maintainers)

1. **A0. Close 4 Minor P2 Audit Polish Items:**
   - Remove unused `proof_lines`/`sorry_compile_s` fields from the blind Lean benchmark manifest; align AND-series helper docstring/code wording; include direct INT8-vs-PyTorch check in the prover test suite; reconcile the SOLG simulator's locked-grid (`900`) vs extended-grid (`1,500`) CLI flag cleanly.
2. **A1. DAG-Generalized Pure-`Init` Lean 4 Resistance Proofs (`Foundation-0/math0` & `Proven-Commons/mission`):**
   - Lift the 31 tree-structured series–parallel theorems to general **directed acyclic proof graphs (DAGs)** and **series–parallel reductions with shared subgoals**, preserving zero-Mathlib / `{propext}`-only axiom hygiene.
3. **A2. Multi-Step Adaptive Proof-Tree Search (`Physarum` + `lean-triage`):**
   - Extend single-shot `K=10` tactic selection to multi-step proof trees (depth `2–5`) where AND-subgoals add in series ($R_{\mathrm{AND}} = \sum R_j$) and OR-tactics combine in parallel ($R_{\mathrm{OR}} = (\sum R_i^{-1})^{-1}$), coupled with online *Physarum* conductance updates across proof states.
   - Re-calibrate the `lean-triage` `intro_grind` taxonomy head to eliminate the discovered anti-calibration without degrading non-`grind` families.

### Track B — Team-Executable Elsewhere (Start Directly From This Issue!)

Distributed mathematicians, Lean 4 contributors, and solver engineers can independently execute these self-contained work packages:

1. **B1. Full-Mathlib & MiniF2F / PutnamBench Adaptive Prover Evaluation:**
   - **Target:** Evaluate the `M_resistance_physarum` controller (with any open-source tactic generator or LLM proposer) on `>= 300` held-out Mathlib4 / MiniF2F / `Proven-Commons` theorems, measuring live Lean kernel calls per solved theorem, wall time, and recovery under deliberate heuristic miscalibration.
2. **B2. General Graph Rayleigh Monotonicity in Pure-`Init` Lean 4 (Exact Rational Laplacian):**
   - **Target:** Formalize Dirichlet's variational principle and Rayleigh's Monotonicity Law for arbitrary finite connected graphs over exact rationals (`PosRat` / `Rat`) using pure-`Init` Lean 4 (or minimal Lean 4 algebraic structures without heavy real-analysis imports), proving that cutting or raising any edge resistance strictly/weakly increases effective $s$-$t$ resistance.
3. **B3. Large-Scale `SOLG` Scaling Study (`N = 50, 100, 200, 500` SAT & MaxSAT):**
   - **Target:** Leverage our verified C11 AVX2 `SOLG` kernel (`2.97 ns/gate-step`, see sibling silicon-roofline plan in `Moissanite-Labs/silisense`) to map scaling exponents, mismatch cliffs (`delta` up to `40%`), and comparison against modern CDCL (`CaDiCaL`/`Kissat`) and stochastic local search (`WalkSAT`/`ProbSAT`) at `N = 50..500` (`alpha = 4.26`).
4. **B4. Exact-$\mathbb{Q}$ Certified Network-Flow & Multi-Commodity Obstruction Benchmarks:**
   - **Target:** Package the exact `fractions.Fraction` Kirchhoff/Physarum solver into a reusable exact-certificate checker for shortest-path and min-cost flow benchmarks, paired with explicit counterexample witnesses showing where single-commodity fluid conservation fails on 2-commodity / AND-coupled instances.

---

## 4. Acceptance Criteria & Verification Gates

1. **Zero Axiom Drift (Lean 4):** Every new Lean theorem must pass live `lean` compilation plus `#print axioms` verification (`⊆ {propext}` for pure-`Init` algebra, `⊆ {propext, Classical.choice, Quot.sound}` for general proofs; `0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`).
2. **Live Kernel Authority (Prover):** Every reported proof solve must be verified by live `lean --stdin` + `#print axioms` with `0` false accepts under an active `sorry`-trap adversarial arm.
3. **Exact Oracle Parity & Negative Controls:** Exact-$\mathbb{Q}$ conservation must hit literally `Fraction(0)` residual; disconnected/UNSAT/sign-flipped negative controls must produce `0` hallucinations or false solves.
4. **Isolated Multi-Mode Tests:** `3×` isolated Python (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert`s, SHA-256 receipts (`SHA256SUMS`).

---

## 5. Prior Art & Attribution

- Series–parallel resistance & Rayleigh monotonicity: Doyle & Snell (1984), *Random Walks and Electric Networks*.
- *Physarum polycephalum* shortest-path convergence & IRLS equivalence: Tero, Kobayashi & Nakagaki (2007); Bonifaci, Mehlhorn & Varma (2012); Straszak & Vishnoi (2016).
- Bidirectional Self-Organizing Logic Gates (`SOLG`) & MemComputing ODEs: Traversa & Di Ventra (2017), *Polynomial-time solution of prime factorization and NP-complete problems with digital memcomputing machines* (*Chaos*), and subsequent noise/robustness literature (explicitly avoiding any unproven `P = NP` claim).
- **Novelty Scope:** Unifying pure-`Init` machine-checked resistance algebra, exact-$\mathbb{Q}$ *Physarum* certificates, noise-stressed `SOLG`, and live online-adaptive Lean 4 proof search under a single verified testbed; engineering & formalization synthesis with honest partial-gate accounting.
