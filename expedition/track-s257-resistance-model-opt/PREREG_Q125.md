# Preregistration: EXP-Q125 (Track S257) — Physical Path of Least Resistance for Model Optimization

- **Status:** LOCKED BEFORE EXECUTION (Arm 1 active; Arms 2–3 locked for subsequent waves)
- **Date:** 2026-12-01
- **Track / Experiment:** `Track S257` / `EXP-Q125`
- **Source Insight:** `$HOME/Projects/expedition/scratch/PI_INSIGHT_RESISTANCE_MODEL_OPT.md`
- **SOP-19 Interposition Receipt:** `INTERPOSE_Q125.json` (`sha256: 58459c5ac58d78450d30e0e457a227aacc53e5126a4ca9b0d945eb6d2c9d4e85`)
- **Upstream Context:**
  - `Track S256` (`EXP-Q123`): Fluid $p$-Laplacian turbulent drag ($p=3$) and *Physarum* conductance erosion ($p \to 1^+$) with IRLS stability damping $h \le 1/(p-1)$.
  - `Track S255` (`EXP-Q124`): Verified hardware roofline & L2/L3 cache-boundary crossover at $N^\star = 256$ (i9-11900H: 1280 KiB L2 @ 147.8 GB/s, 24 MiB L3 @ 57.1 GB/s, DRAM @ 22.3 GB/s; top-2/8 sparse MoE peaks at $6.47\times$ speedup at $d = 256$).
  - `Track S254` (`EXP-Q122`): Real group-disjoint micro-model datasets (`m4-steelman-lens`, `m5-lean-triage`, `m6-harness-oracle`).

## 1. SOP-19 Turn-0 Domain-Stripped Interposition (Law-5 Anti-Smuggling)

Running `portal_ingest_interpose.py` on the domain-stripped primitives (`convex_covering_packing`, `ellipsoid_affine_whitening`, `discrete_sign_pruning_mask`, `zeroth_order_evolution_perturbation`, `physical_mechanics_field`, `stochastic_diffusion_landscape_control`, `spectral_inertia_duality`) surfaced hits across 3 pillars:

1. **Optimization & Quantization (`SiliQuant` / `Weft` — Tracks S110, S111, S132):**
   - *Exact transfer:* Discrete pruning masks (`Arm 1b`), mixed-precision bit allocation under convex distortion bounds (`Arm 2`), and anisotropic covariance/conductance preconditioning (`Arm 3`).
   - *Obstruction guard:* Vocabulary ("energy", "flow", "resistance") is never accepted as proof; every operator must define an explicit functional, exact conservation/monotonicity law in $\mathbb{Q}$, and a matched empirical baseline.
2. **Physical Engineering (`Point-Charges` / `OptiFab` — Tracks S20a, S21d):**
   - *Exact transfer:* Nonlinear convex dissipation potentials $\Phi_p(u) = \sum_e L_e |u_e|^p$ and damped fixed-point relaxation with stability step $h \le 1/(p-1)$.
3. **Pure Math / Formal (`Track S105`, `Track S161`):**
   - *Exact transfer:* Exact-$\mathbb{Q}$ (`fractions.Fraction`) verification of energy decrease, simplex conservation, and fixed-point convergence with zero floating-point approximation.

## 2. Law-4 Novelty & Prior-Art Accounting (`N0` Default)

All claims default to **`N0` (synthesis / empirical characterization)** unless blinded non-Claude multi-architecture verification establishes a strict, reproducible Pareto improvement (`N1`):
- **Prior art explicitly credited:** Fedus et al. (2021) Switch Transformer & Lepikhin et al. (2020) GShard auxiliary load-balancing loss; DeepSeek-V3 (2024) / Ergo auxiliary-free `router_bias`; Tero et al. (2007), Bonifaci et al. (2012), & Straszak-Vishnoi (2016) *Physarum* conductance dynamics and IRLS/$p$-norm flow; Amari (1998) natural gradient; Dong et al. (2020) HAWQ-V2 Hessian mixed-precision; Williams-Waterman-Patterson (2009) Roofline.
- **Honest verdict policy:** Every kill gate is computed strictly from serialized quantitative results (`ARM1_RESULTS.json`) with zero hardcoded booleans. Outcomes are logged honestly as `PASS`, `PARTIAL`, or `FALSIFIED` (never upgraded by post-hoc metric shopping).

---

## 3. Arm 1: Fluid $p$-Laplacian MoE Routing & *Physarum* Continuous Pruning (ACTIVE)

### 3.1 Exact-$\mathbb{Q}$ Operators (Zero-Float Oracle)
1. **Turbulent $p=3$ Back-Pressure Resistance:**
   For expert load vector $u \in \mathbb{Q}_{\ge 0}^E$ ($\sum_{e=1}^E u_e = 1$) and canonical scale $c = E^{p-1} = E^2 \in \mathbb{Q}_{>0}$:
   $$R_e(u_e) = 1 + c \cdot u_e^{2}, \qquad q_e(u) = \frac{a_e / R_e(u_e)}{\sum_{j=1}^{E} a_j / R_j(u_j)}, \qquad u^{(t+1)} = (1 - h) u^{(t)} + h q(u^{(t)})$$
   with exact rational damping $h = 1/4 \le 1/(p-1) = 1/2$.
   - Verify in `fractions.Fraction`: (i) exact simplex conservation $\sum_e u_e^{(t)} = 1$, (ii) strict reduction in max-expert overload $\max_e u_e^{(T)} < \max_e u_e^{(0)}$, (iii) strict decrease in turbulent dissipation energy $\Phi_3(u) = \sum_e u_e^3$ and resistance potential $\mathcal{E}_3(u) = \sum_e (u_e + \frac{c}{3} u_e^3)$, (iv) strict increase of overload and energy under the R5 inverted-pressure operator $R_e^{\mathrm{inv}}(u_e) = (1 + c u_e^2)^{-1}$.
   - Also verify discrete multi-token sequential routing with heterogeneous rational affinities $a_e \in \mathbb{Q}_{>0}$: turbulent back-pressure strictly lowers max-expert token share and $\Phi_3(u)$ relative to greedy zero-drag routing.
2. ***Physarum* Continuous Conductance Erosion ($p \to 1^+$):**
   $$D_{k, t+1} = (1 - \gamma) D_{k, t} + \eta |Q_{k, t}|^{\mu}, \qquad \gamma, \eta \in \mathbb{Q}_{>0},\ \gamma < 1,\ \mu \in \{1, 2\}$$
   - Verify in `fractions.Fraction`: (i) exact geometric collapse of zero-flux channels $D_{k, t} = (1 - \gamma)^t D_{k, 0}$, (ii) exact fixed-point contraction $|D_{k, t} - \frac{\eta}{\gamma} |Q_k|^\mu| = (1 - \gamma)^t |D_{k, 0} - \frac{\eta}{\gamma} |Q_k|^\mu|$ for active channels, (iii) Bonifaci-Mehlhorn parallel-pipe selection where a lower-resistance channel captures strictly increasing flow share while higher-resistance parallel channels erode monotonically.

### 3.2 Matched Neural MoE Benchmarks (Pure Python Stdlib CPU, `<300 MiB` RAM)
- **Seeds:** `[42, 137, 2026]` (bit-identical initialization and mini-batch order per seed across all routers).
- **Architecture:** $E = 8$ experts, top-$k = 2$ routing, `ReLU^2` expert FFN ($d_{\mathrm{in}} \to d_h \to C$, $d_h = 16$), strictly identical trainable parameter count across all routers, matched Adam optimizer (`lr = 0.015`, `beta1 = 0.9`, `beta2 = 0.999`, `weight_decay = 1e-4`), matched mini-batch size `B = 32`, matched epochs (`E_m6 = 30`, `E_zipf = 25`).
- **Datasets (BOTH run across all 3 seeds):**
  1. **Real Track S254 Dataset (`m6_harness_oracle`, 5-class `task_lane`):**
     - Source: `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/oracle_corpus.jsonl`
     - Fail-closed SHA-256 check: `2ee7a38bd063ca2a092cd3117157ebfb5bab443e65b245d69edd753b4a7a556b`
     - Exact pre-existing group-disjoint splits: `train = 593`, `val = 137`, `test = 182` (100% of corpus, zero subsampling, zero split modification).
     - Train-only feature extractor (`d_in = 48`): top-43 class-discriminative TF-IDF vocabulary terms fit strictly on `train` (chi-squared ranking + L2 doc normalization) concatenated with 5 train-standardized structural cues (log char len, log token len, line density, symbol density, uppercase ratio).
  2. **Controlled Zipfian-Skewed Multi-Regime Benchmark (`zipf_regime8`, 4-class):**
     - 8 latent input regimes in $\mathbb{R}^{24}$ ($d_{\mathrm{in}} = 24$), each with a distinct regime-specific nonlinear classification boundary (XOR-like quadrant + linear component so expert specialization genuinely matters).
     - Training split (`N_train = 960`) sampled with heavy Zipfian skew $P(r) \propto (r + 1)^{-1.35}$ (head regime $\sim 16\times$ more frequent than tail regime) to stress-test expert collapse.
     - Validation (`N_val = 320`, balanced 40/regime) and held-out test (`N_test = 480`, balanced 60/regime) evaluate both accuracy and macro-F1 so expert starvation directly penalizes held-out quality.
- **Matched Routers:**
  - `B0_softmax_naive`: standard top-2 softmax gating, zero auxiliary loss.
  - `B1_softmax_aux`: Switch/GShard top-2 softmax + $\alpha_{\mathrm{aux}} E \sum_e f_e \bar{P}_e$ ($\alpha_{\mathrm{aux}} = 0.05$).
  - `B2_router_bias`: DeepSeek-V3 / Ergo sigmoid top-2 + aux-free sign-step `router_bias` ($\gamma_{\mathrm{bias}} = 0.005$, unbiased affinity combining weights).
  - `M_turbulent_p3`: Parameter-free turbulent $p=3$ back-pressure conductance router: $g_e(x) = \sigma(z_e(x)) / (1 + (E u_e)^{p-1})$, current-normalized top-2 combining weights $w_e = g_e / \sum_{j \in S} g_j$, IRLS-damped EMA load tracker $\eta_u = 0.25 / \max(1, p - 1)$, **zero auxiliary loss, zero hand-tuned bias step**. Test inference uses frozen training-end equilibrium $u_e^{\mathrm{train}}$ (zero test-batch leakage).
  - **$p$-Sweep:** `M_turbulent_p1.5`, `M_turbulent_p2.0`, `M_turbulent_p3.0`, `M_turbulent_p4.0` across all 3 seeds on both benchmarks to verify the physical regime transition.

### 3.3 Phase 1b: *Physarum* Continuous Structural Pruning ($p \to 1^+$)
- Executed on the 3-seed trained `M_turbulent_p3` models (and checked on `B0_softmax_naive` models as cross-check) across sparsities $s \in \{25\%, 50\%, 75\%\}$ of the $E \times d_h = 128$ expert hidden channels (strictly matched binary channel masks, zero post-pruning fine-tuning, zero test-split leakage).
- Comparators:
  - `M_physarum_prune`: Iterative continuous conductance erosion $D_k(t+1) = (1 - \gamma) D_k(t) + \eta (\tilde{Q}_k(D(t)))^\mu$ ($\gamma = 0.2, \eta = 0.2, \mu = 1.25, T = 20$) driven by actual training-split routed activation-gradient energy flux $|Q_k(D)|$, re-evaluated dynamically as conductances erode so surviving channels absorb redistributed flow; bottom-$s$ channels masked.
  - `B0_magnitude_prune`: One-shot static L1 channel weight norm $\|W_{1,e,h,:}\|_1 + \|W_{2,e,:,h}\|_1$; bottom-$s$ channels masked.
  - `B1_random_prune` (`R5_random_prune` control): Seeded uniform random channel mask at exact sparsity $s$.

### 3.4 Mandatory R5 Falsification Controls (Arm 1)
1. `R5_inverted_pressure`: Replace division by $R_e(u_e) = 1 + (E u_e)^2$ with multiplication by $(1 + (E u_e)^2)$ (rewarding congestion). **Must** strictly worsen expert load CV and max-expert share vs `M_turbulent_p3` on both benchmarks.
2. `R5_shuffled_labels`: Permute training labels deterministically per seed (`M_turbulent_p3` exact same architecture/hyperparams). Held-out test Macro-F1 **must** collapse to chance ($\le 0.28$ on 5-class M6; $\le 0.32$ on 4-class Zipfian).
3. `R5_random_prune`: Random 75% channel pruning **must** strictly trail `M_physarum_prune` on mean held-out test Macro-F1 across both benchmarks.

---

## 4. Arm 2 & Arm 3 Preregistration Summary (Locked for Subsequent Waves)

### Arm 2: Silicon-Impedance-Aware Series-Parallel Mixed-Precision Quantization
- **Operator:** Series-parallel distortion-vs-latency circuit where sequential transformer depth amplifies quantization error in series and parallel heads/experts combine in parallel, coupled to measured hardware roofline latency $T_{\mathrm{roof}}(b_j)$ capturing the `EXP-Q124` $N^\star = 256$ L2/L3 cache cliff. Solved via exact-$\mathbb{Q}$ *Physarum* IRLS / KKT water-filling.
- **Matched Baselines:** `B0` uniform 4-bit; `B1` cache-blind diagonal-Fisher bit allocation; `M_imp_sp` impedance-aware series-parallel allocation at matched average `bpw` and latency budget.
- **R5 Control:** Inverted-impedance allocation (assigning high precision to least-sensitive/highest-latency tensors -> must strictly worsen KL-latency Pareto frontier).

### Arm 3: *Physarum* Conductance-Guided Anisotropic Zeroth-Order / `LoRA-ES`
- **Operator:** Per-subspace conductance $G_k(t)$ updated by positive reward-improvement flux vs reflected back-pressure decay $-\gamma G_k$, focusing finite forward-pass budgets (`500..2000` evals) along low-resistance loss valleys.
- **Matched Baselines:** `B0` isotropic ES; `B1` diagonal natural-ES / CMA-ES; `M_physarum_es` across ill-conditioned quadratic/Rosenbrock valleys ($\kappa = 10^4$) and real micro-model fine-tuning.
- **R5 Control:** Scrambled conductance updates -> collapses back to isotropic `B0`.

---

## 5. Explicit Kill Gates (`KG-0 .. KG-5`)

| Kill Gate | Scope | Exact Quantitative Pass Criterion |
|---|---|---|
| `KG-0` | Exact-$\mathbb{Q}$ & R4 | Exact `Fraction` Theorems Q1 (turbulent energy/overload reduction + R5 inversion) & Q2 (*Physarum* decay/fixed-point/competition) all `True`; `3x -I` parity passes with 0 warnings, 0 bare `assert`s, 0 `audit-check` failures. |
| `KG-1` | Arm 1a Routing | On BOTH M6 and Zipfian (3-seed mean): `M_turbulent_p3` has strictly lower test/train load CV than `B0_softmax_naive`, load CV $\le \text{CV}(\text{B2\_router\_bias}) + 0.05$, held-out test Macro-F1 $\ge \text{F1}(\text{B0\_softmax\_naive}) - 0.01$, AND $p$-sweep shows lower load CV at $p=3.0$ than $p=1.5$. |
| `KG-2` | Arm 1b Pruning | Across 3 seeds & sparsities $\{25\%, 50\%, 75\%\}$ on BOTH benchmarks: `M_physarum_prune` strictly beats `B1_random_prune` at 75% sparsity AND achieves mean test Macro-F1 $\ge$ `B0_magnitude_prune` (averaged over the 3 sparsity levels). |
| `KG-3` | Arm 1 R5 Controls | ALL 3 R5 controls trigger cleanly: (a) `R5_inverted_pressure` load CV $> \text{CV}(\text{M\_turbulent\_p3})$ on both benchmarks; (b) `R5_shuffled_labels` Macro-F1 $\le 0.28$ (M6) and $\le 0.32$ (Zipfian); (c) `R5_random_prune` 75% Macro-F1 $< \text{M\_physarum\_prune}$ on both benchmarks. |
| `KG-4` | Arm 2 (Stage 2) | `M_imp_sp` achieves $\ge 5\%$ lower KL at matched latency OR $\ge 10\%$ faster wall-time at matched KL vs `B0`/`B1`, with R5 inverted-impedance failing. *(Deferred: `PENDING_ARM2`)* |
| `KG-5` | Arm 3 (Stage 2) | `M_physarum_es` requires $\ge 20\%$ fewer forward evaluations to reach target val loss vs `B0` without higher variance, with R5 scrambled conductance collapsing to `B0`. *(Deferred: `PENDING_ARM3`)* |

---

## 6. Preregistration Amendment 1 (Pre-Full-Run Diagnostic — Law 2 Steelman)

- **Original Locked SHA-256:** `47a067e5a9a68ef8dc9cc317789886774f8089242049238062fdf72631d7afe5`
- **Diagnostic Trigger (1-seed 8-epoch `--quick` smoke test ONLY; full 3-seed run NOT yet executed):**
  During the 1-seed smoke test, the memoryless proportional-only fast-EMA formulation $R_e(u_e) = 1 + (E u_e)^{p-1}$ reduced online training load CV cleanly and monotonically across $p \in \{1.5, 2.0, 3.0, 4.0\}$ (`trCV: 0.78 -> 0.39 -> 0.37 -> 0.21 -> 0.11` on M6; `0.55 -> 0.29 -> 0.23 -> 0.14 -> 0.09` on Zipf), **but exposed a genuine control-theoretic obstruction when frozen for static single-sample test inference**: pure proportional drag on discontinuous top-$k$ gating forms a chattering limit cycle around $u_e \approx 1/E$, so freezing a single mid-cycle EMA snapshot spikes static test CV (`teCV = 0.81`).
- **Transparent Amendment (Zero Hiding):**
  1. Retain the memoryless proportional-only operator as explicit diagnostic arm `M_turb_p3_prop` in `ARM1_RESULTS.json` and `ARM1_REPORT.md` to document this proportional-vs-integral obstruction honestly.
  2. Evaluate the Law-2 steelman **Adaptive Integral Turbulent Wall Resistance** (`M_turbulent_p3` and $p$-sweep $p \in \{1.5, 2.0, 3.0, 4.0\}$):
     $$\tilde{R}_e^{(t+1)} = R_e^{(t)} \cdot \left(\frac{1 + (E f_e^{(t)})^{p-1}}{2}\right)^{h_p \cdot \text{cos\_mult}(t)}, \qquad R_e^{(t+1)} = \frac{\tilde{R}_e^{(t+1)}}{\left(\prod_{j=1}^E \tilde{R}_j^{(t+1)}\right)^{1/E}}$$
     with zero free hyperparameters ($h_p = \frac{1}{E \max(1, p-1)}$), exact uniform fixed point at $f_e = 1/E$ (where $\frac{1 + 1^{p-1}}{2} = 1$), zero auxiliary loss, and zero hand-tuned bias step.
  3. Match the R5 inverted-pressure control (`R5_inverted_pressure`) to the exact same operator with inverted sign ($g_e = \sigma(z_e) \cdot R_e$, rewarding congestion).
  4. Keep all kill-gate thresholds `KG-0 .. KG-5` **strictly unchanged** (also adding exact-$\mathbb{Q}$ Theorem Q1c verifying the rational integral turbulent wall resistance fixed-point and contraction law).

