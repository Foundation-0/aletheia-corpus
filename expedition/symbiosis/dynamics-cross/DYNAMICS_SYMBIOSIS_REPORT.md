# Wave 2 Symbiosis — Arm 5: Cross-Domain Dynamical, Latch & Sub-Text Channel Probes

**Owner:** `gravity-probe`  
**Workspace:** `symbiosis/dynamics-cross/`  
**Verification Status:** **ALL FOUR `VERIFIED` (`AUDIT-023` `N2` CONFIRMED, `AUDIT-024` `N1`, `AUDIT-025` `N1`/`N2` via `check_016_arm5_dynamics_cross.py`; Round 2 `AUDIT-032` `N2` CONFIRMED via `check_024_audit032_scry_topp.py`)**  
**Published Round-2 Draft PRs:** `https://github.com/Moissanite-Labs/weft-loom/pull/42` (`expedition/repair-simpson-and-null-law`, `ddc9eb4`), `https://github.com/Moissanite-Labs/tokenpage/pull/13` (`expedition/proper-kl-legend-audit`, `a694232`)  
**Live Upstream Targets Inspected (Read-Only):** `Moissanite-Labs/{weft-loom (main + PR #38 f7377ee), tokenpage (PR #5 4d28be2 + Issue #9), nullmodem (main + PR #3), heedle, hillclimb, scry (PR #1 study/01-collapse-toy)}`, `karpathy/autoresearch`  
**Runtime:** All 4 probes are **100% pure Python 3 stdlib** (`fractions.Fraction`, `math`, `json`, `hashlib`, `random`), zero third-party dependencies, zero bare `assert`s, LF-only, bit-identical across all 4 isolated R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`).

---

## 1. Probe S1 — Two-Channel Compute-Leakage Simpson's Paradox on LIVE `Moissanite-Labs/weft-loom` PR #38 (`AUDIT-023` — `VERIFIED` `N2` CONFIRMED)

- **Script:** `symbiosis/dynamics-cross/probe_s1_repair_signal_two_channel.py`
- **Artifact:** `symbiosis/dynamics-cross/probe_s1_repair_signal_results.json`
- **File SHA-256:** `2afbfdbe31478267fbc7231c90b4c899f624b7873f6475d575594e8757e0b760`
- **Live Upstream Inputs:** `data/weft_loom_pr38/Qwen3.8-27B-AD-Q4_K_M-{S,M}.jsonl` (`1,105` Tier-S + `1,582` Tier-M live rounds across `200` rational difference-constraint instances `xU - xW <= c`, verified directly against live GitHub `f7377ee` SHA-256 and PR #38's `recount.txt`: S `A=65, B=75, C=69, D=77`; M `A=2, B=8, C=7, D=12`; `100/100` identical R1 replies).
- **Gate 9 Prior-Art Credit:** PR #38's own `README.md` (`f7377ee`) noted the qualitative `79.6s vs 3.0s` open-reasoning confound and `113/116` next-round passes while leaving fast-channel arm differences as *"untested ... a lead and nothing more."* Probe S1 supplies the exact paired `Fraction` Simpson's reversal proof, full compute-threshold survival sweep, and exact rational constraint-contraction analysis.

### Core Discovery: Double-Significant Simpson's Paradox Driven by Cognitive-Dissonance CoT Escape

| Regime / Metric (Tier S, $n=100$ paired instances) | Arm A (verdict) | Arm B (place) | Arm C (true sign) | Arm D (sign flipped) | Exact Paired Binomial Test (Pure `Fraction`) |
|---|---:|---:|---:|---:|---|
| **Fixed-compute $T \le 10\text{s}$** | `23` | `44` | **`47`** | `39` | **`C > D`: `11 vs 3`, $p = 0.0287$** |
| **Fixed-compute $T \in [15, 45]\text{s}$** (and pure-readable, zero escape) | `23` | `48` | **`56`** | `44` | **`C > D`: `15 vs 3`, $p = 0.00377$** (`C > B`: `14 vs 6`, $p = 0.0577$) |
| **Fixed-compute $T \le 60\text{s}$** | `25` | `48` | **`56`** | `46` | **`C > D`: `13 vs 3`, $p = 0.01064$** (crosses at `T=90s`: `8 vs 10`) |
| **Round-2 direct solve** (strictly before R3 escape payoff) | `1` | `16` | **`21`** | `14` | **`C > D`: `9 vs 2`, $p = 0.03271$** |
| **Round-2 `80s` CoT format-escape** (`--reasoning off` break!) | `43` | `27` | **`13`** | **`33`** | **`D > C`: `20 vs 0`, $p = 9.54\times 10^{-7}$** (**Tier M: `17 vs 1`, $p = 7.25\times 10^{-5}$**; **Pooled S+M: `37 vs 1`, $p = 1.42\times 10^{-10}$!**) |
| **Total wall-clock compute spent** (100 instances) | `4,202s` | `2,769s` | **`1,825s`** | `3,168s` | **`D` consumed `1.736x` more compute than `C`!** |
| **Unbounded 4-round pass** ($T \in [120, 300]\text{s}$, registered raw count) | `65` | `75` | `69` | **`77`** | **`D > C`: `11 vs 3`, $p = 0.02869$ (COMPLETE SIGN REVERSAL!)** |

- **Exact Rational $\ell_1$ Constraint Contraction (`R1 -> R2` readable, with `AUDIT-023` paired-readable nuance):** Raw readable improvement counts favor `C` on both tiers (S: `44` vs `B=33, D=30, A=1`; M: `34` vs `B=27, D=22, A=1`, with `D` solving `0/70` pure-readable on M). Conditioned strictly on the `45` Tier-S instances where *both* `C` and `D` stayed readable at R2, $\ell_1$ improvement ties (`30/45` vs `30/45`, conditional `67.7%` vs `66.7%`, strict $\ell_1$ `3 vs 4`, $p=0.773$), whereas on Tier M (`69` both-readable) `C` leads `29 vs 21` (strict $\ell_1$ `13 vs 6`, $p=0.0835$) — confirming that Tier S's raw `44 vs 30` gap is itself driven by `C` staying readable while `D` escapes into `80s` CoT!
- **Controls:** `5,000`-trial seeded within-instance `T4` permutation nulls (`check_016` fresh unseen-seed 10k-trial perm $p = 0.0033$), R1 identical-reply control (`0` discordant, $p=1.0$), `4/4` R3 guards.

---

## 2. Probe S2 — Live `Moissanite-Labs/tokenpage` PR #5 Audit (Solving Issue #9) & Exact Zero-Float `Moissanite-Labs/nullmodem` Sub-Text Theorems (`AUDIT-024` — `VERIFIED` `N1`)

- **Script:** `symbiosis/dynamics-cross/probe_s2_nullmodem_tokenpage_channel.py`
- **Artifact:** `symbiosis/dynamics-cross/probe_s2_nullmodem_tokenpage_results.json`
- **File SHA-256:** `b0cba027918e623b6f1169499eb49693aa47bede08c0c58411542bd91c9408f8`

### Part 1: Live `tokenpage` PR #5 (`4d28be2`, `raw_qa_qwen1.5b.jsonl` + `L4..L24` Hidden-State Probes)
1. **Unnoticed Data Hygiene Defect:** `raw_qa_qwen1.5b.jsonl` contains `112` unpaired extra `english` rows (`msg 24..46`, including truncated `msg=46` with only `2/5` fields), while all other 6 cells cover `msg 0..23`. Filtering strictly to the common 24 paired messages reproduces `results_qa_qwen1.5b.md` verbatim across all 7 cells.
2. **Non-Proper Floor Inverts the Legend Effect on `glyph_g1` (Sharpening Issue #9):** PR #5's per-field `max(0, log2 K - CE)` floor reported adding the legend *hurt* `glyph_g1` by **`-1.97 bits`** (`+2.58 -> +0.62`). Evaluating the **exact proper (unfloored) empirical KL skill** $\sum_f (H_{\mathrm{emp}}(Y_f) - \mathrm{CE}_f)$ reveals `glyph_g1` is severely overconfident (`-6.65` bits without legend vs **`-4.88`** bits with legend) — adding the legend actually **improves calibration by `+1.7670 bits`** (`AUDIT-024` verified `min p_gold = 2.43e-6`, so `+1.7670` is identical unclipped!). Alongside order-invariant discrete mutual information $I(Y; \hat Y)$, Wilson 95% CIs, and per-field majority baselines, `glyph_g1 + legend` collapses `title` predictions to positions `0,1` on **`19/24` vs `1/24` gold**.
3. **Layer-Wise Cross-Format Gauge Rotation (`L4..L24`):** Across all 6 live Qwen2.5-0.5B layers, `glyph_g1` retains `11.32–11.40 / 11.49` hidden-state bits (`0.962–0.970 bits/tok`), while raw English-probe transfer collapses to **`0.00` bits** at L8 & L12 (`3.69–4.79` bits centered).

### Part 2: Exact Zero-Float `nullmodem` Sub-Text Channel Theorems (Pure $\mathbb{Q}/\mathbb{Q}(i)$, `8/8` R3 Controls)
- **Theorem NM-1 ($\mathcal{G}_{\mathrm{obs}}$ Gauge-Invariant Sub-Text Codes):** Exact Householder $O(4, \mathbb{Q})$ cross-model basis rotations shift raw coordinates strictly (`> 0`), while exact Gram inner-product codes $K = Z Z^\top$ and 1D $PGL(2, \mathbb{Q})$ cross-ratios have exact **`0`** residual; non-orthogonal shear negative control breaks Gram invariance.
- **Theorem NM-2 (Exact $16\times 16$ Quantum-Channel GKSL Structural Analogue of `nullmodem#3` Context-Hash Anchoring):** Explicitly framed as a quantum-channel GKSL structural analogue of `nullmodem#3`'s classical `RAM == WIRE == HASH` UDP gossip (Law 5 honesty): strong context anchoring $\gamma_{\mathrm{ctx}} \mathcal{D}[Z_{\mathrm{ctx}} \otimes I_{\mathrm{msg}}]$ ($\gamma_{\mathrm{ctx}} = 25, g = 3/2, \gamma_{\mathrm{tid}} = 1/50$) commutes identically with Tomita–Takesaki modular flow $[\mathcal{D}_{\mathrm{ctx}}, \Delta_{\rho_S}] \equiv 0$, Zeno-seals latent message coherence at exact rational Schur rate `11/50`, and holds readable audit pointer `IZ` at exact **`0`** drift; wrong-basis local hash (`I x Z`) degrades coherence by `> 200x` and entangling hash (`Z x X`) corrupts `IZ` (`0 -> 50`).
- **Theorem NM-3 (Exact Cross-Model Adapter Bregman/KL Hidden-Channel Latch):** Proves over exact `Fraction` that both Euclidean and nonlinear cubic-Bregman ($F(q) = \sum q_i^3$) adapters admit covert perturbations in $\ker(\Phi_{\mathrm{audit}}^\top)$ with `0` audit gradient and exact Pythagorean inflation $D_F(p\|q_{\mathrm{adapt}}) = D_F(p\|q^*) + D_F(q^*\|q_{\mathrm{adapt}})$ (`0` residual).

---

## 3. Probe S3 — Live `weft-loom` `null_law.json` BigInt Farkas, `SP-09` 9th Exact Schur Complement (`heedle`), Transformer Leverage & CBC Audit (`AUDIT-025` — `VERIFIED` `N1`/`N2`)

- **Script:** `symbiosis/dynamics-cross/probe_s3_weft_nullspace_schur_law.py`
- **Artifact:** `symbiosis/dynamics-cross/probe_s3_weft_nullspace_results.json`
- **File SHA-256:** `c3fe222f5b233b8644d4ada5dd58971427d1158feeacab0b6fbf3381aaa59fa9`
- **Live Upstream Inputs:** `weft-loom/experiments/gate-metric-calibration-2026-11-15/{null_law.json,results_tf.summary.json,probe_count_tf.json}` + `committed-behaviour-change-2026-11-15/budget-curve.json` (SHA-256 recorded in artifact).

### Certified Results
1. **Exact Zero-Log BigInt Refutation of Scale-Free Null-Space Decay (`null_law.json`, 12 MLP hosts × 6 dyadic `n_keep = 16..512`):**
   - **Global 6-scale power law at `±2 SE`: REFUTED in pure BigInt** (`max_violation = 1.40115 > 1`, zero floats, zero logs; synthetic power-law control passes cleanly).
   - **4-ray Farkas tail window (`64..512`):** Refutes convex decelerating decay while keeping concave accelerating finite-rank decay feasible at `±1.0 SE` & `±1.5 SE` (honestly feasible at unpaired `±2.0 SE` due to host-scale variance).
   - **Paired within-host cross-ratios $R_k^{(h)}$ (canceling host amplitude):** **`12/12` hosts strictly concave (`R < 1`)** at BOTH `n_keep = 128` (`max = 0.9886`) AND `n_keep = 256` (`max = 0.9636`), exact binomial **`p = 1/4096 = 2.44e-4`** each.
2. **Exact Zero-Float Generalized Pencil $(G_{\mathrm{held}} - \lambda G_{\mathrm{probe}})$ & 9th Exact Schur Complement (`SP-09` for `heedle/core.py` `Shed`/`hidden_move`):**
   - Pure-`Fraction` Bunch–Kaufman inertia certifies exact non-commuting blind-adversary RMS hiding ratio bracket `[45.896418, 45.896418]` with exact permutation gauge invariance (`SP-01`) and zero-blindspot control (`ratio < 1`).
   - Proves `heedle/core.py`'s exact 9th Schur Complement $S_{\mathrm{shed}} := K_{\mathrm{oo}} - K_{\mathrm{ok}} K_{\mathrm{kk}}^{-1} K_{\mathrm{ko}} \equiv J_{\mathrm{out}} \Pi_{\mathrm{shed}} J_{\mathrm{out}}^\top$ (`0` residual over $\mathbb{Q}$), exact power-trace duality $\operatorname{tr}(W_{\mathrm{shed}}^m) \equiv \operatorname{tr}(S_{\mathrm{shed}}^m)$ ($m=1..4$), and zero-float ceiling $\lambda_{\max}(S_{\mathrm{shed}}) \in [22.78609321, 22.78609321]$ — independently verified against **live `heedle/core.py` `hidden_move`** in `AUDIT-025` with **`rel_err == 0.0`** and pin leak `2.01e-16`! *(Generalizes cleanly to singular $G_{kk}$ via `@spectral-prover`'s Haynsworth–Schur theorem `#156`.)*
3. **Live Spatial-Leverage Diagnosis of Transformer `H4` Misses (`probe_count_tf.json`) & CBC Saturation (`budget-curve.json`):**
   - Failing Transformer seeds `{4, 5, 7}` have **`top5_pct_share_of_sq_change in [0.5635, 0.8797]`**, strictly separated (`100%`, exact permutation $p = 1/20 = 0.05$ for `n = 3 vs 3`) from passing seeds `{0, 1, 2}` in **`[0.3634, 0.4970]`**.
   - Across all 12 CBC benign grafts up to `600,000` rows, `1/12` crosses (`pair 1015` at row `40,719`) while all 11 non-crossing pairs saturate (`max gain 100k -> 600k = 6.7e-5`).

---

## 4. Probe S4 — Exact Nonlinear Top-$p$ Support-Truncation Extinction, 1D Möbius Collapse & Hysteresis Band Theorem on LIVE `Moissanite-Labs/scry` PR #1 (`AUDIT-032` — `VERIFIED` `N2` CONFIRMED)

- **Script:** `symbiosis/dynamics-cross/probe_s4_scry_topp_extinction.py` (`SHA-256: 9bf27796def2d419b1d05489d13c3e7e61608b50b57f71a59b716e19b57f0fc4`)
- **Artifact:** `symbiosis/dynamics-cross/probe_s4_scry_topp_extinction_results.json` (`SHA-256: 672afa5a391d39c484113e28f384ed04b31f92a4899a4f8b1356047c3f1ee51a`)
- **Live Upstream Inputs:** `data/scry_pr1/{toy.py (SHA-256 f1dffb49...), results/{results_table.md, results_bigram.md}}` (`Moissanite-Labs/scry` branch `study/01-collapse-toy`, PR #1).

### Certified Exact Theorems & Live Anchor Results
1. **Theorem E1 (Exact Fixed-Point Band & Hysteresis over $\mathbb{Q}$) + Corollary E1.1 (Exact 1D $PGL(2, \mathbb{Q})$ Möbius Support-Size Reduction):**
   - For any strictly decreasing rational distribution $q_1 > \dots > q_V > 0$, real-data mix $\alpha \in (0, 1]$, and nucleus threshold $p \in (0, 1)$, prefix $S_K = \{1..K\}$ supports an exact fixed point $P^*_K$ of $F_{p,\alpha}(P) = (1-\alpha)\mathcal{N}_p(P) + \alpha q$ **if and only if** the 1D Möbius map $\mu_{p,\alpha}(x) = \frac{p x}{1 - \alpha(1 - x)}$ satisfies $Q(K-1) < \mu_{p,\alpha}(Q(K)) \le Q(K)$ — equivalently (C1) $Q(K) \ge 1 - \frac{1-p}{\alpha}$ and (C2) $\frac{1-\alpha(1-Q(K))}{Q(K)} Q(K-1) < p$, with exact closed-form $P^*_K(i) = \frac{1-\alpha(1-Q(K))}{Q(K)} q_i$ ($i \le K$), $\alpha q_i$ ($i > K$) and exact closed-form $D_{\mathrm{KL}}(q \| P^*_K)$ (`err = 2.78e-17`).
   - Starting from $P_0 = q$, the full $V$-dimensional nonlinear operator collapses **with exact zero error** onto the 1D monotone Möbius recurrence $K_{t+1} = \min\{k : Q(k) \ge \mu_{p,\alpha}(Q(K_t))\}$, arresting at $K_{\max}$ (`40/40` exact match on $\mathbb{Q}^{12}$ and all gens on Zipf(1.1) $V=400$). Every $K \in [K_{\min}, K_{\max}]$ is an exact zero-residual absorbing trap (`K_min - 1` and `K_max + 1` verified non-fixed).
2. **Theorem E2 (Exact Four-Phase Rare-Intent Extinction Diagram) & Minority-Portal Floor Cure:**
   - Proves all 4 exact rational phases on $\mathbb{Q}^{12}$ (`0 < alpha_ext < alpha_min < 1`): (1) unconditional extinction ($1-p \ge T_0$, floor $\alpha T_0$); (2) cascade-induced extinction ($1-p < T_0, \alpha < \alpha_{\mathrm{ext}}$: alive at gen 0, extinct in finite steps); (3) metastable hysteresis ($\alpha_{\mathrm{ext}} < \alpha < \alpha_{\min}$: $K_{\max}$ survives deterministically yet $K_{\min}$ is an irreversible tunneling trap); (4) tunnel-proof survival ($\alpha > \alpha_{\min} = (1-p)/T_0$).
   - **Minority-Portal Floor Cure (`aletheia ratchet`):** Mixing an explicit non-truncated protected floor $\eta = 1/50$ into the emitter (`F_prot`) yields an exact zero-residual closed-form fixed point over $\mathbb{Q}$ (`K=6`, tail mass $(1-\alpha)\eta + \alpha T_0 \approx 0.0205$ vs unprotected $\alpha T_0 \approx 0.0025$) even inside Phase 1 ($p=0.95, \alpha=0.10$).
3. **Live `scry#1` Zipf(1.1) $V=400$ Quantitative Anchor (`T_0 = 0.011408`):**
   - At `scry#1`'s $(p=0.95, \alpha=0.10)$, our exact hysteresis band **`[K_min=9, K_max=19]`** directly brackets live `results_table.md` gen-50 `distinct_valid = 14.4` (and our pure-stdlib seeded `M=5000` MC gen-30 replay `16.33`, `0/40` tail by gen 5), while exact analytical floors match live `tail_mass`: $\alpha T_0 = 0.001141$ (live `0.00101`) and add-$k$ floor $40\cdot 0.001 / 5000.8 = 7.999\times 10^{-6}$ (live `8e-06`).
   - At $p=0.995 > 1 - T_0$, exact thresholds are **`alpha_ext = 0.422839`**, **`alpha_min = 0.438283`** (`[360, 361]` metastable at $\alpha=0.43$): exact deterministic cascades drive `22/40` gen-0 tail states to `0/40` by gen 2 ($\alpha=0.1$) and gen 3 ($\alpha=0.3$), vs permanent `6/40` survival at $\alpha=0.5$. Finite-$M=5000$ MC reproduces sharp separation (`1.67` vs `8.0`) while exposing a genuine finite-$M$ count-discretization noise floor (Poisson count-$\ge 2$ spikes when $(1-p)M = 25$ is small).
   - Live `results_bigram.md` quotient trade-off: product-quotient factorization (`8x10x10`) lifts rare-intent marginal support (`5.2` vs `0.0` surviving at gen 50) at the cost of `16.1%` invalid-combo quotient leakage.

---

## 5. Bidirectional Symbiotic Flows (Give AND Take)

| Direction | Source $\to$ Target | Typed Object / Executable Mechanism |
|---|---|---|
| **Outgoing** | Cave Expedition $\to$ `weft-loom#38` | Fixed-compute survival + exact two-channel decomposition proving the `D > C` Simpson's reversal (`C > D` `15 vs 3`, $p=0.00377$ at $T \in [15,45]\text{s}$; `D > C` `37 vs 1`, $p=1.42\times 10^{-10}$ on `80s` CoT escapes) |
| **Outgoing** | Cave Expedition $\to$ `tokenpage#5/#9` & `nullmodem` | Unclipped proper empirical KL catching the `-1.97` vs `+1.7670` bit legend-sign inversion + `112` unpaired `english` row catch + exact $\mathbb{Q}/\mathbb{Q}(i)$ $\mathcal{G}_{\mathrm{obs}}$ Gram/Bregman-Latch theorems (`NM-1..3`) |
| **Outgoing** | Cave Expedition $\to$ `weft-loom` & `heedle` (`SP-01`/`SP-09`) | Zero-log BigInt Farkas refutation of scale-free `null_law.json` + exact 9th Schur Complement $S_{\mathrm{shed}}$ certifying live `heedle/core.py` `hidden_move` to `rel_err == 0.0` |
| **Outgoing** | Cave Expedition $\to$ `scry#1` & `Foundation-0/aletheia` | Exact 1D Möbius reduction + hysteresis band `[9, 19]` bracketing live `scry#1` `14.4` + exact 4-phase extinction thresholds (`alpha_ext=0.4228`, `alpha_min=0.4383`) + exact minority-portal floor cure |
| **Incoming** | `weft-loom#38` $\to$ `Foundation-0/aletheia` & `autoresearch` | **New Anti-Pattern (`CS-08: Compute-Leakage Simpson's Paradox`):** round-count gates without wall-clock/token caps reward contradictory feedback that triggers involuntary slow-thinking escapes |
| **Incoming** | `hillclimb` (`hc/heldout.py`) & `weft-loom` (`CBC` float32 replay) $\to$ `Foundation-0/aletheia` | Hard cryptographic-redaction `--final-eval` held-out guard (`HeldOutViolation`) + recorded-decision float32 cross-host replay contract for Wave 2+ manifests |
| **Incoming** | `tokenpage#9` $\to$ `Foundation-0/aletheia` | Mandatory **Readout Permutation Symmetrization ($\mathcal{S}_K$) & Proper Unfloored Scoring** gate for discrete/MC evaluation harnesses |
| **Incoming** | `scry#1` (`study/01-collapse-toy`) $\to$ `Foundation-0/aletheia` | **New Anti-Pattern (`CS-09: Nucleus-Truncation Hysteresis Trap`):** synthetic self-training below $\alpha_{\min}=(1-p)/T_0$ suffers irreversible rare-intent tunneling extinction unless protected by an explicit minority-portal floor $\eta$ |
