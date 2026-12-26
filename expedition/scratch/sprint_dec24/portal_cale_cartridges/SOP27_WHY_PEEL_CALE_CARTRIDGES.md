# SOP-25 × SOP-27 Recursive Why-Peel & Law-5 Braiding: Portal `#813` (`LPI-365`, `ParkingSoman/Cale_Experimentation`)
> **Verdict:** `PARTIAL_CONVERGENCE` (`CERTIFIED BEDROCK` for `LPI-31/32` trace-slice localization + `[D, D_gate]=0` mixed-precision input-wall sidestep; `FALSE_BEDROCK_SUSPECT` as standalone reasoning core without `1.94B` backbone + `12.80 GB` PLE).
> **Scope & Hygiene:** Strict `H4` (zero forbidden tooling/references), CPU-only (`0` GPU), zero external PRs/issues opened, `PRIV=0`. Grounded strictly in MIT `Cale_Experimentation@a2c0a5f1e4`, Apache-2.0/MIT HF manifests, and `strike_ml6_factored_gauge/FINDINGS.md` (`63b2b0de`); **zero** quarantined license-null repos read.

---

## 1. Trace-Slice Paradox (`T1–T4` False-Bedrock Sieve)
*Question: Why does 1-trace carving lift Math `5/24 -> 16/24` strict (`20/24` raw), super-additive `Math+Py` `0/12+1/12 -> 5/12` SciCode, & `0.5%` ShellGuard `93.3% / 0.993 AUROC`, yet standalone `PLE=OFF` `3B` scores **`0/69`** strict and OOD `<think>` loops hit **`83.3%`** (`513/616`) vs `18.0%` (`23/128`) in-domain?*

- **T1 (Isolate Hidden Frozen Capacity):** `Qwen4-35B-A3B` retains an **untouched `1.9425B`-param (`2.584 GB`) 40L dense backbone** (`30` GDN + `10` QSA + `shared_expert` + `hc_count=4` + `lm_head`) PLUS an **untouched `12.800 GB` (`40.96 GB` BF16) SSD-mmap 3-gram PLE table** at `ple_layer_ids=[2]`. Thus `0.5%` ShellGuard (`0.161B` routed) is actually a **`15.75 GB`** inference stack where `0.5%` routed channels act as a task-aligned linear readout calibrated by single-vector `donor_bias` (`[9.63, 10.87]`, lifting raw `71.7% -> 93.3%`).
- **T2 (Control Swap — PLE Removal & OOD Routing Starvation):**
  1. **`PLE=OFF` `3B` (`0/69` strict):** Removing `40.96 GB` of pre-trained layer-2 n-gram lexical features AND dropping 4 layers (`L3,L16,L24,L30`) injects an unrecoverable layer-2 covariate shift under `0` SGD, shattering formatting/closure before MoE carving runs.
  2. **OOD `<think>` Loops (`83.3%`, `91.4%` trapped pre-`</think>`):** Under `nofallback` routing (`w_live = where(is_live, t_w, 0.0)`, no renorm), the frozen teacher router still dispatches OOD tokens to **carved-to-zero** experts. Surviving mass $Z = \sum_{j\in S_{\text{live}}} p_j \to 0$ starves residual updates so the autoregressive decoder orbits a frozen-backbone limit cycle without crossing the `</think>` logit threshold (`scale_comp=True` only rescales global norm for the calibration distribution).
  3. **`loudness` vs `G_pull` Crossover:** At `12.5%` keep (`655K` ch), `loudness` (`19/24`, `1` loop) beats `G_pull` (`15/24`) because preserving total $\ell_2$ activation mass protects multi-step generative trajectories; at `0.5%` keep (`26K` ch, 1-token classification), `G_pull + G_dec` beats `loudness` (`71.7% / 0.316 Brier` vs `53.3% / 0.643`) by projecting directly onto $W_{\text{lm}}[\text{choice\_ids}]$.
- **T3/T4 Bedrock Verdict:** **CERTIFIED BEDROCK** for `LPI-31/32` functional-slice localization (beating `bare_0pct` & `rand_0p5pct` chance `0.43–0.56` AUC); **`FALSE_BEDROCK_SUSPECT`** as a standalone small reasoning model (`0/69` `PLE=OFF`, `0/24` free-form math at `3B`, `83.3%` OOD loops).

---

## 2. Commutator Collision (`[D_mask, D_gate] = 0`) vs `ML-5b`/`ML-6` (`71.05%` Input-SSE Wall) & `ML-4B` (`143/144` Parseval Router Law)

### 2.1 Exact Algebra: Can Diagonal Carving Sidestep `ML-6`'s `71.05%` Input-Projection SSE Wall?
- **Exact Commutation (`ML-5b` Contrast):** In `ML-5b`, every dense residual rotation $R\in O(d)$ collided with diagonal loop/filter/RMSNorm gates $D_{\text{gate}}$ (`dim z = 0` on Dory `3,072/3,072` & Inkling `2,304/2,304`; `288/1,178,880` on Gemma-4), forcing `ML-6` to stay output-only and leaving **`71.05%` of `KH` pooled SSE** trapped in input projections $W_{\text{in}} D_{\text{gate}} x$. In contrast, ANY diagonal channel mask or positive diagonal scale satisfies:
  $$\bigl[D_{\text{mask}},\, D_{\text{gate}}\bigr] \equiv 0, \qquad \bigl[D_{\text{scale}},\, D_{\text{gate}}\bigr] \equiv 0.$$
- **Exact Law-5 Split (What Sidesteps vs What Does NOT):**
  1. **NO smooth intra-group rotation from binary masks:** A binary mask $D_{\text{mask}}\in\{0,1\}^{d\times d}$ on input *columns* cannot delocalize within-group outliers across 64-element RTN blocks (zeroing an outlier column destroys signal).
  2. **YES — Trace-Routed Output-Row Carving + Mixed-Precision (`S-01`) Directly Sidesteps the `71.05%` Input Wall!** Masking/partitioning along the **output rows** of $W_{\text{in}}$ (`W_up`, `W_gate`, `W_q/k/v`) commutes identically with BOTH $D_{\text{gate}}$ AND elementwise `SiLU`/`ReLU²`. **Exact-$\mathbb{Q}$ bit-budget theorem:** Upgrading the top-$\rho = \frac{1}{8}$ (`12.5%`) trace-selected input rows from `W4 -> W6` costs only $\rho\cdot 2 = \mathbf{\frac{1}{4} = +0.25\text{ bpw}}$ (`+6.25%` over 4 bpw) while cutting quantization variance on task-critical input rows by **$\mathbf{\frac{15}{16} = 93.75\%}$** with **`0.000` diagonal-gate error**! Paired with positive diagonal `D_scale` (`SmoothQuant`/`AWQ` commuting with $D_{\text{gate}}$), this cleanly attacks `ML-6`'s `71.05%` input-SSE wall without violating `ML-5b`'s centralizer theorem.

### 2.2 Missing Top-k Renormalization vs `ML-4B` (`143/144` Parseval Router Law)
- Let surviving top-8 routing mass be $Z = \sum_{j\in S_{\text{live}}} p_j \in (0, 1]$.
  - **Cale `nofallback` ($c=1$):** shrinks layer output by $Z$ $\implies$ bias $(1-Z)\mu$ drives `83.3%` OOD loop collapse when $Z \to 0$.
  - **Naive renorm ($c=1/Z$):** when $Z \ll 1$ (`1` stray expert survives), amplifies noisy output by $1/Z$ and perpendicular variance by $1/Z^2$ (`100×` amplification at $Z=\frac{1}{100}$!), colliding directly with `ML-4B`'s `143/144 = 99.31%` perpendicular bulk-error sensitivity!
  - **Exact Bayes / James–Stein Damped Renorm (verified over $\mathbb{Q}$):** Minimizing $\mathbb{E}\|c Z \hat y - y\|^2$ with noise-to-signal ratio $\lambda = \sigma^2/\mathbb{E}\|y\|^2$ yields
    $$c^*(Z) = \frac{1}{Z + \lambda(1-Z)}, \qquad c^*(1) = 1,\quad \lim_{Z\downarrow 0} c^*(Z) = \frac{1}{\lambda}\text{ (bounded!)}.$$
    At $\lambda=\frac{1}{4}$: $Z=\frac{3}{4}\implies 1.231\times$ (`eff=0.923` vs `0.750` `nofallback`), $Z=\frac{1}{2}\implies 1.600\times$ (`eff=0.800`), while at OOD $Z=\frac{1}{100}$ multiplier caps at `3.883×` (`eff=0.039`, clean abstention without `100×` blowup!).

---

## 3. `Issue #12` Surprise: `Dory 2.0-4B-Q6_K` (`6/6` on `X1-X6`, `32/32`) vs Carved `Qwen4-5.9B` (`3/6`) & `q4_0` KV Collapse
1. **Recurrent Depth Beats Static Carving on Unseen Multi-Pillar Reasoning (`M3` Validation):** `Dory 2.0-4B-Q6_K` (`3.20 GiB`, `k=4` loops × `24` shared middle layers, `100%` intact dense weights) beats `Qwen4-5.9B` (`22.69 GB` incl. PLE, `core_meta.json` `mean_heldout_rel = 0.4773`, `cos = 0.860–0.911`, zero-renorm `nofallback`) **`6/6` vs `3/6`** on Cale's own unseen `X1-X6` holdout (`Nanbeige4.3-3B` looped `2×22L` hits `5/6`!). Directly confirms `M3` (`QWEN4_WHY_PEEL_AUDIT`): iterative depth composes intact circuits across OOD tasks without dead-slot routing holes.
2. **Exact Bare Operator Behind `q4_0` KV Collapse (`7/8 -> 5/8 -> 4/8` on Stage 1-Hard):** Under `LPI-360` §5.2's reachable-ball decoding threshold ($d > 2\epsilon S_L$), `q4_0` symmetric KV (`15` levels / cap `7`) injects **`(255/15)^2 = 289×`** higher quantization noise variance (`(127/7)^2 = 329.16×` on symmetric cap `7` vs `127`, `17–18.1×` amplitude!) than `q8_0`. On long multi-turn tool probes, `17×` key perturbation pushes the tool-evidence key into the self-prior distractor ball, triggering prior hijack (`K2-Horizon` `Q4_K_M -> Q6_K` cures the identical threshold crossing). **Direct `CrystalSpec v7` / `LPI-357` Law:** pin Dory's `6` NoPE full-GQA KV layers at `>= q8_0` (never `q4_0`).

---

## 4. Covering-Design LP (`quotient-lp-bounds`), `kernels#46` vs `1.59–6.43×` Pad Bloat, & Falsifiable Stage-1 GPU Protocol

### 4.1 Exact Covering-Design LP & `kernels#46` Ragged Dispatch
- **Multi-Task Covering LP (`math0/quotient-lp-bounds`):** Selecting shared channel mask $x\in\{0,1\}^M$ covering $T$ tasks with trace scores $s^{(t)}\ge 0$ and retention targets $\gamma_t$ relaxes to $\min \sum_i x_i$ s.t. $\sum_i s_i^{(t)} x_i \ge \gamma_t\|s^{(t)}\|_1\;\forall t$, with exact dual $\max_{\lambda\ge 0} \sum_t \lambda_t \gamma_t\|s^{(t)}\|_1 - \sum_i \max(0, \sum_t \lambda_t s_i^{(t)} - 1)$. Exact-$\mathbb{Q}$ witness (`3` channels: shared `(1,1)` + `2` disjoint): independent $K_{\text{Math}}+K_{\text{Py}} = 2 > K_{\text{LP}}^* = 1 = \text{dual}(\frac{1}{2},\frac{1}{2})$, explaining `Math+Py` super-additivity (`0+1 -> 5/12`) and certifying suboptimality of fixed-weight `combine_scores`.
- **`kernels#46` (`1.914 ms` NVFP4) vs `1.59–6.43×` Pad Bloat (`B1`/`B3`):** Cale's coarse 1–4 bucket dense packing pads ragged experts with dead zero columns (`5.9B`: `6501/4096 = 1.5872×`; `12.5%` specialists: `2.05–2.14×`; `jev_shell_0p1`: `4212/655 = 6.4305×`, **`3557/4212 = 84.45%`** pure dead-slot waste!) and executes `gather_qmm` over sentinel dead slots plus a per-layer CPU sync (`core_moe.py:251-255`). `kernels#46`'s per-expert ragged offset dispatch `offs[e]..offs[e+1]` cuts pad bloat to `1.00×` with `0` host syncs.

### 4.2 Falsifiable `LPI-31/32 × LPI-365` Stage-1 GPU Protocol (Queued Behind `subq-savant-1.5` Sweep — `$0` GPU Now)
Compare `4` byte-matched arms across `3` seeds (`101/202/303`) on `Dory 2.0-4B` (`8 GiB` native, `q8_0` KV) + `Inkling-2-Mini` / `Qwen4` `S-01` slice:
- `Arm 0`: dense `SQ4-E8Y`/`W4` baseline (`ML-6` output gauge `B` or `KH`);
- `Arm 1`: trace-selected input-row mixed precision (`W6` on top-`12.5%` trace rows + `W4` rest, `+0.25 bpw`, `loudness` vs `G_pull` vs `S-01`, damped renorm $c^*(Z)$, `0` gate crossing);
- `Arm 2`: **matched random-channel null** (same per-layer row counts, uniform random);
- `Arm 3`: **matched frequency-only null** (top-`12.5%` generic WikiText-2 activation frequency, zero task trace).

| Kill Gate | Falsifiable Criterion (Zero-Overlap Eval w/ Identifier+Paraphrase Audit) | Kill Trigger |
|---|---|---|
| **`KG-CALE-1`** | `Arm 1` beats BOTH `Arm 2` (random) & `Arm 3` (freq) by `>= +15 pp` on held-out tasks (3/3 seeds) | Fails vs frequency null $\implies$ generic salience, not slice localization |
| **`KG-CALE-2`** | `+0.25 bpw` trace-routed `W6` input rows cut `ML-6` task-probe input SSE `>= 35%` at `0.000` gate err | `< 35%` cut or `> 0` diagonal-gate error $\implies$ KILL input-wall claim |
| **`KG-CALE-3`** | Damped $c^*(Z)$ keeps OOD `<think>` loops `<= 25%` (vs `83.3%`), AND `q8_0` KV holds `8/8` Stage 1-Hard vs `q4_0` drop | OOD loops `> 25%` or `q4_0` KV deployed on Dory GQA $\implies$ HOLD |
| **`KG-CALE-4`** | Ragged offset packing (`kernels#46` style) holds pad ratio `<= 1.05×` & `0` host syncs | Pad `> 1.05×` or any `np.asarray` device sync $\implies$ KILL kernel |

---

## 5. `SOP-23` Triage of the `5` Verified MIT-Repo Bugs (`B1–B5`, Staged — Zero PRs Sent Pre-PI Sign-Off)
1. **#1 Highest-Impact Peer PR (`B1` + `B4`, ~25 LOC + unit tests, instant mergeability, MIT `Cale_Experimentation`):**
   - `B1` (`export_standalone_6b.py:308-311` + `core_meta.json` + README): sync `spec.bits_routed` & `budget.bits_routed` to actual `moe_bits=4` (fixing stale `6`), log exact `keep_channels=1,310,720 (25.0%)`, `(density_gu=0.40, density_dn=0.65)`, `padded_slots=2,080,320 (1.587×)`, and `5.897B` nz in `12.781B` 4-bit slots (resolving the "`87.5%` cut" README contradiction).
   - `B4` (`smorgasbord/jev_eval.py:220-247`): return `donor_bias` and emit calibrated `cal_pred`/`cal_probs` alongside raw `probs` in `predictions[]` (matching `carve.py:278`).
2. **#2 Peer PR (`B3` + `B5` — Runtime & Audit Hardening):**
   - `B3` (`core_moe.py:251-255,193-210`): eliminate per-layer `np.asarray(routes)` + `np.flatnonzero` CPU sync in multi-bucket prefill via device-side bucket scatter/offset dispatch and skip empty buckets in decode.
   - `B5` (`smorgasbord/audit.py:55-86`): add identifier-token Jaccard + `n=4` non-stopword shingle audit to close the `n=6` stopword paraphrase/function-name blind spot.
3. **#1 Quick HF Discussion Note (`B2`):** politely flag stray `3.705 GB` temp file `.ple-00002-of-00003.safetensors.Uj3FFGcGHE` on `Qwen4-35B-A3B-Programmable-Cartridges-MLX` for 1-click deletion.
