# Stage-3 v3.1 Live RTX 3080 Postmortem: `SOP-25` Inversion & `SOP-27` Recursive Why-Peel (`H4=0`)

## 1. Run Provenance & `SOP-25` Expectation-Mismatch Ledger
- **Artifact:** `gpu_run_r3/stage3_v3_1_gpu_results.json` (`run_id=stage3-v31-20261226T212109Z-263543-11931`, NVIDIA GeForce RTX 3080 Laptop GPU, `27m48s`, `guarded_run_rc=2`, `POST_EXIT_VRAM_MIB=2.0`, `slot=140.0s`, `eqW=10.631T` exec FLOPs, `hd/sparse/decode_attn=triton`, `use_wd_csd=true`). All `16` pre-GPU sealed files (`SHA256SUMS`) left untouched.
- **Expectations vs Observed Reality (`SOP-25` Inversion Table):**
  1. **Fix 3 (`fused_bf16_alibi_decode.py`):** Expected `~1,180–1,200 B/s` (`~2.0x` `llama`). **Observed: `1,741.00 / 1,738.88 B/s` = `2.947x / 2.937x` `llama` (`590.74 / 592.15 B/s`)** at `0.0000` logit error & `1.0000` argmax match! **Massively exceeded target (`+45.7%` above Stage-2!).**
  2. **Fix 4 (`hybrid_alibi_joint_pos_nope_kmeans` + `wd=0` on `1D` + `max_ent_reg_coef=0.02`):** Expected `>=50%` certified pruning (`~60–75%`). **Observed: `96.17% / 96.76%` token pruning (`97.26% / 97.99%` cluster pruning), `0` cert violations, `max_ratio=0.0318 / 0.0239`, `0.0000` e2e logit error, `WD-CSD inv_err <= 1.67e-14`!** **Massive over-sharpening surprise (`H3` hit exact `126/128 = 98.44%` ceiling -> signal of sink/hard collapse!).**
  3. **Fix 1 + Fix 2 (`Pre-Norm` + `per_example_balanced_ce_loss`):** Expected `copy_uniform@256 >= 0.90`, `copy_uniform@1024 >= 0.50`, AND sharper LM margins. **Observed:**
     - `EqW` vs `qwen4_mini` **FLIPPED TO HUGE PASS** (`+0.132 / +0.130` S370, `+0.182 / +0.174` S371 vs v3.0 `+0.019..+0.034`), lifting `KG-V3.1-1` from `10/16` (v3.0) to **`14/16` PASS**.
     - **THREE SHOCKING MISMATCHES:** (a) **`copy_uniform` stayed dead at `1/199` chance (`0.0036/0.0042` S370, `0.0051/0.0052` S371)**; (b) **LM regressed `+0.11..+0.51` nats on `Same-Data`/`EqW` across ALL 4 arms** vs v3.0 (`fc` `SD256: 1.98->2.27`, `EqW256: 1.72->1.83`; `qwen4` `SD256: 2.19->2.71`; `llama` `SD256: 2.25->2.40`) and `EqT LM256` vs `llama` stayed short of `+0.05` (`+0.0111` S370, `-0.0195` S371); (c) **Seed 370 `KG-V3.1-3` failed even though `fc_static_deep_v3` passed every clause (`2.947x`, `96.17%`, `0` viol)** — solely due to baseline `llama`'s `126/128 = 0.984375 < 0.99` BF16 tie-flip (`err=0.1875`).

---

## 2. `SOP-27` Recursive Why-Peel (`T1–T4` False-Bedrock Sieve)

### 2.1 Master Unifying Equation (One Formula Explains All 3 Mismatches)
$$\mathrm{SNR}_{\mathrm{eff}}(k) = \underbrace{\frac{w_k^2/n_k}{\sum_{j=1}^B w_j^2/n_j}}_{\text{Loss Var Share}} \cdot \underbrace{\min\!\Bigl(1,\frac{g_{\mathrm{clip}}}{\|g_{\mathrm{tot}}\|_2}\Bigr)}_{\text{Clip Throttle}} \cdot \underbrace{\mathbb{I}\!\bigl[\lambda_{\mathrm{ent}}(t)\ll|\nabla_{\log\tau}\mathcal{L}_k|\bigr]}_{\text{Anti-Freeze Window}} \cdot \underbrace{S_k(T_{\mathrm{slot}})}_{\text{Steps in }140\mathrm{s}}$$

### 2.2 Peel 1 (`T1` — Loss Engineering Defect): Why `per_example_balanced_ce_loss` Created a `21.63x` Variance Bomb
- **Analytical Proof (`L=256, B=16`: `8` LM × `256` tok + `8` tasks, $N_{\mathrm{tot}} = 2351.8$ tok):** Under per-sequence weights $w_i$ ($\sum_i w_i = 1$), each supervised token gets weight $w_i / n_i$, so relative to minimum-variance `token_mean` ($w_i \propto n_i$, Cauchy-Schwarz optimum), the batch gradient variance multiplier is
  $$V_{\mathrm{mult}}(w) = \left(\sum_{i=1}^B n_i\right)\sum_{i=1}^B \frac{w_i^2}{n_i}.$$
  - `token_mean` ($w_i \propto n_i$, v3.0): $V_{\mathrm{mult}} = \mathbf{1.00\times}$, LM `87.16%` weight, `copy_uniform` `1.54%` (`56.8:1` diluted), `state_*` `0.09%`.
  - **`per_example` ($w_i = 1/16$, v3.1):** $V_{\mathrm{mult}} = \mathbf{21.63\times}$ (**`4.65x` std**)! The `2` unsolvable `1`-token tasks (`state_parity`, `state_nonabelian`, $n_i=1$, irreducible entropy $\ge \ln 2, \ln 4$) receive **`256.0x`** per-token amplification and absorb **`84.89%`** of theoretical batch variance, collapsing LM to `1.33%` and leaving `copy_uniform` at **`1.18%`**!
  - **Variance-Normalized `sqrt_token` ($w_i \propto \sqrt{n_i}$, v4 fix):** Every sequence contributes **equal variance** ($w_i^2/n_i = \text{const}$): $V_{\mathrm{mult}} = \mathbf{1.33\times}$ (**`16.3x` less variance than v3.1**), LM recovers `76.12%` weight (`50.0%` var), `state_*` drops to `12.50%` var, and `copy_uniform` variance share jumps **`5.3x`** (`1.18% -> 6.25%`)!
- **Direct Live-Model Gradient Dissection (`fc_static_deep_v3`, `L=256, B=16`, avg over 6 stratified batches, `ent_prog=1.0`):**

| Component | `n_sup` | Step-0 `||g_full||` (`E[g^2]` Share) | Step-120 `||g_full||` (`E[g^2]` Share) | Step-120 `||g_attn||` (`cos_a`) | Step-120 `grad(log_temp)` `[H0, H1, H2, H3]` |
|---|---:|---:|---:|---:|---|
| `LM (8/16)` | `2048.0` | `1.658` (`14.79%`) | `0.551` (`14.10%`) | `0.143` (`0.430`) | `[+0.00081, +0.00126, +0.00154, -0.00061]` |
| `copy_uniform` | `31.8 / 37.0` | `0.493` (**`1.31%`**) | `0.221` (**`2.28%`**) | `0.049` (`0.151`) | **`[+0.00011, +0.00008, +0.00017, +0.00014]`** |
| `recall_exact` | `8.0` | `0.781` (`3.28%`) | `0.388` (`6.99%`) | `0.084` (`0.241`) | `[+0.00041, +0.00047, +0.00021, +0.00060]` |
| **`state_parity`** | **`1.0`** | **`2.780` (`41.61%`)** | **`0.605` (`17.05%`)** | **`0.145` (`0.369`)** | `[-0.00004, +0.00010, +0.00156, +0.00035]` |
| **`state_nonabelian`** | **`1.0`** | **`2.360` (`29.99%`)** | **`0.801` (`29.87%`)** | **`0.222` (`0.641`)** | `[+0.00000, -0.00003, -0.00300, -0.00012]` |
| **`ent_reg(0.02)`** | `0` | `0.022` (`0.00%`) | `0.020` (`0.02%`) | `0.013` (`0.037`) | **`[-0.00335, -0.00418, -0.00387, -0.00437]`** |

  - **Confirmed:** `state_parity + state_nonabelian` (`2` random tokens!) hijack **`71.60%`** (Step 0) / **`46.92%`** (Step 120) of total squared gradient norm, pushing `||g_full|| = 4.215` (Step 0, `0.237x` clip) / `1.519` (Step 120, `0.659x` clip) -> **explaining BOTH the `+0.11..+0.51` nats LM drop across ALL 4 arms AND why `per_ex` failed to boost `copy_uniform` SNR (`1.31–2.28%`)!**

### 2.3 Peel 2 (`T1/T2` — Premature Step-380 Entropy Collapse + Sink Lock-In)
- **Exact Code Bug (`train_and_falsify_stage3_v3_1.py:981`):** `prog = min(1.0, max(train_only_s / slot_seconds, seen_examples / target_eq_work_ex))`. Because `target_eq_work_ex = 6,071` examples = **`380` steps (`5.6%` of the `6,771`-step run!)**, `delayed_cosine_ent_coef(prog, warmup_frac=0.20, max_coef=0.02)` turns ON at **Step `76` (`1.1%` of run!)** and hits **FULL BLAST `0.02` (`4x` v3.0, with `wd=0` on `log_temp`) at Step `380` (`5.6%` of run!)**!
- **Direct Measurement:** At Step 120 (`ent_prog=1.0`), `ent_reg`'s `log_temp` gradient (`[-0.00335..-0.00437]`) is **`22x–52x` stronger** than `copy_uniform`'s opposing warm-search gradient (`[+0.00008..+0.00017]`) on ALL 4 heads!
- **Trained Telemetry Proof (`gpu_run_r3`):** `log_temp` shot up to `[1.33, 1.36, 1.62, 2.59]` (S370, `exp=13.29`, `max_dot=75.2` nats) and `[0.39, 0.97, 2.34, 1.98]` (S371, `exp=10.41`, `max_dot=58.9` nats). NoPE `H3` hit **`16,128 / 16,384 = 98.44%`** cluster pruning (`126/128` on EVERY step = hard `min_keep_clusters=2` ceiling, `118/128` clusters dropped on ALL 128 steps!) with **`0.0000` e2e logit error** — proving `NoPE` attention collapsed onto `k_null` / 1–2 hyper-sharp local sinks before global induction could form!
- **Cross-Arm Smoking Gun:** Under the exact same `per_ex` loss & `lr=1e-3`, `llama` (ZERO `ent_reg`) broke out to `recall_exact = 0.1230 / 0.1113` (`24x` chance) and `copy_uniform = 0.0320 / 0.0261` (`6x` chance), whereas BOTH `fc_static_deep_v3` and `fc_v3_nope_warm` (both hit by Step-380 `ent_reg=0.02`, `nw` S371 `log_temp[0]=3.511`, `exp=33.5`!) stayed dead at `0.0039–0.0117`!

### 2.4 Peel 3 (`T2` — Grokking Sample-Complexity Threshold & 7-Way Controlled CPU Causal Proof)
- **7-Way Parallel CPU Ablation (`CUDA_VISIBLE_DEVICES=""`, `L=64, bs=16, 400 steps = 6,400 ex`, shipped `fc_static_deep_v3`, `seed=370`):**

| Run (`L=64, bs=16, 400s`) | `copy_u@64` | `copy_u@128` | `LM@64` nats | Grad Clip `%` (`med ||g||`) | Final `log_temp` | Causal Finding |
|---|---:|---:|---:|---:|---|---|
| `A_pure_lr3e3_noent` | `0.0466` | `0.0328` | `5.3317` | `8.5%` (`0.72`) | `[0.03, 0.30, -0.02, 0.12]` | `6,400` pure ex is **pre-cliff** (`16K` pure -> `97.14%`!) |
| `B_pure_lr3e3_ent002_imm` | `0.0440` | `0.0328` | `5.3672` | `8.8%` (`0.73`) | **`[0.98, 0.56, 0.48, 0.81]`** | `ent=0.02` spikes `log_temp` to `~1.0` in just 400s! |
| `C_pure_lr1e3_noent` | `0.0596` | `0.0328` | `5.2471` | `28.2%` (`0.93`) | `[0.04, 0.15, 0.09, 0.10]` | `lr=1e-3` viable pure, still needs `>10K` eff. examples |
| **`D_copy2st_lr3e3_perex`** | **`0.0155`** | **`0.0100`** | `5.3283` | **`55.0%` (`1.03`)** | `[-0.00, 0.07, 0.12, -0.05]` | **`2` `state_*` toks under `per_ex` crush `copy_u` `3x`!** |
| **`E_copy2st_lr3e3_sqrt`** | **`0.0440`** | **`0.0228`** | `5.3412` | **`11.0%` (`0.77`)** | `[-0.04, 0.21, 0.06, -0.02]` | **`sqrt` restores `3x` `copy_u` & `5x` lower clipping!** |
| **`F_mixed_v31_perex_ent`** | **`0.0000`** | `0.0085` | **`2.1391`** | **`100.0%` (`1.83`)** | `[0.10, 0.18, 0.09, 0.08]` | **Exact v3.1: `100%` clip saturation + LM drag!** |
| **`G_mixed_sqrt_lr1e3_noent`** | `0.0052` | `0.0057` | **`2.0306`** | **`72.5%` (`1.08`)** | `[0.03, 0.09, 0.01, 0.01]` | **`sqrt` improves LM `-0.1085` nats & cuts `med_g` `-41%`!** |

- **Exact Sample-Complexity Verdict (`FALSE_BEDROCK_CONFIRMED` for `copy_uniform`):** Prior CPU proof (`V3_1_FINDINGS.md`) required `500s × bs=32 = 16,000` **pure** `copy_uniform` examples (`lr=3e-3, L=64`) to cross the grokking cliff (`4.66%` at `6,400` -> `97.14%` at `16,000`). Live v3.1 gave `fc` only `6,771` total `copy_uniform` examples (`1/16` batch share, `1.3–2.3%` variance share, `100%` clip throttle, `L=256`, `ent=0.02` from step 380). Neither `fc` nor `llama` (`3.20%`) crossed the phase-transition threshold under this diluted mixture.

### 2.5 Peel 4 (`T1` Kernel Tax + Honest `T3/T4` Structural Capacity Wall on `EqT LM256`, + `T1` Baseline Flake on `KG-V3-3`)
- **Throughput Tax (`T1`, Exact Iso-Example Interpolation):** Across BOTH v3.0 and v3.1, `llama / fc` step ratio is locked at **`1.591x` (S370) / `1.337x` (S371)** (`10,769/6,771` & `8,972/6,710`, vs v3.0 `1.579x / 1.333x`) because `architecture_v3_1.py:2017-2026` runs explicit unfused FP32 $T \times T$ attention + entropy while `llama` runs fused CUDA Flash-2 BF16 SDPA (plus ALL 4 arms lost `11–20%` raw steps in v3.1 from multi-kernel `per_example_balanced_ce_loss` + `2`-group AdamW + per-step `capture_full_training_snapshot` CPU clones). That `1.34–1.59x` throughput deficit alone costs `fc` **`0.0737` nats (S370) / `0.0448` nats (S371)** — at iso-example (`N=108K`), `fc` leads `llama` by **`+0.0998` nats (S370)** and **`+0.0379` nats (S371)**!
- **Honest `T3/T4` Capacity/State-Bottleneck Wall (`N > 100K` In-Domain `LM256`):** Between `EqW` (`6.1K`) and `EqT` (`108–172K`), `5L` `llama`'s in-domain `LM256` log-linear slope (**`-0.1912 / -0.1975` nats/e-fold**) is consistently steeper than `fc_static_deep_v3`'s (**`-0.1587 / -0.1543` nats/e-fold**). **Why?** `4` layers of `HouseholderDelta` carry only `4 × (4 × 16 × 16) = 1,024` recurrent state floats/layer (`4,096` total), and the lone `L=3` attention layer had `96.5%` of its attention mass compressed away by Step-380 `ent_reg=0.02`. `5L` full softmax attention has higher in-window (`T<=256`) associative capacity at `N>100K`, at the exact `T4` price of **`+1.41 / +1.33` nats `4x` OOD collapse** and **`2.94x` slower 4K decode**.
- **`KG-V3.1-3` Seed 370 Baseline Flake (`T1`):** Counterfactual `kg_validator.py` replay proves flipping ONLY `llama`'s `decode_4k_exact_graph.graph_vs_eager_argmax_match` from `126/128 = 0.984375` (`err=0.1875`, BF16 SDPA tie-flip in `baselines_v3.py:446`) to `1.0` flips Seed 370 `KG-V3.1-3` from `False` -> **`True`**!

---

## 3. Concrete `Arch-Genesis v4` Engineering Blueprint (`@carbon-arch-leap`)
1. **KEEP (Verified Breakthroughs):** Pre-Norm residual highway (`embed=1.0`, `1/sqrt(2*n_sub)` scaling), `Triton HouseholderDelta` (`C=32` IEEE FP32), `fused_bf16_alibi_decode.py` (**`1,741 B/s = 2.94x` `llama`, `0.0` err**), `hybrid_alibi_joint_pos_nope_kmeans` + Kubo-Ando `WD-CSD` (**`96.2–96.8%` pruning, `0` viol**), decoupled `wd=0.0` on `1D` params.
2. **MUST FIX (5 Exact Upgrades):**
   - **V4-1 (Loss):** Replace `per_example_balanced_ce_loss` ($w_i=1/B$, `V_mult=21.63x`) with **Variance-Normalized Sqrt-Token CE** ($w_i = \sqrt{n_i}/\sum_j \sqrt{n_j}$, `V_mult=1.33x`, `16.3x` variance cut) across ALL arms.
   - **V4-2 (Entropy Schedule & Head Exemption):** Fix `train_and_falsify_stage3_v3_1.py:981` to use `prog = min(1.0, train_only_s / slot_seconds)` ONLY (`warmup_frac >= 0.70`, `max_ent_reg_coef <= 0.005`), AND **exempt `1` NoPE induction head (`H2`) from `ent_reg`** so global retrieval never sink-collapses (`H0/H1` ALiBi + `H3` NoPE still clear `>=70%` certified pruning!).
   - **V4-3 (Training Kernel & Snapshot Tax):** Fuse `L=3` training ALiBi+QKNorm attention in Triton Flash-2 (eliminates `1.34–1.59x` step gap -> `+0.045..+0.074` nats `EqT LM256`!) and only snapshot `opt` state in the final `2.0s` of `slot_seconds`.
   - **V4-4 (State Capacity & Induction Exposure):** Lift `HouseholderDelta` recurrent state `4x` (`hd_head_dim: 16 -> 32`, `4,096` floats/layer, trading MLP width at iso-param) OR test a `2`-layer MQA/GQA (`1` KV head -> `2.5x` smaller KV than `5L Llama`, native 2-hop induction + steeper high-data `LM256` slope); use `lr = 2.5e-3` cosine + `2x` induction batch quota (or curriculum warm-start) to clear the `~12K` grokking cliff cleanly.
   - **V4-5 (Baseline Graph Parity):** Cast `StaticLlamaDecoder` SDPA inputs/accum cleanly or gate baseline tie-flips symmetrically so a baseline `0.1875` BF16 argmax tie cannot falsify the primary arm's `KG-V3-3`.
3. **MUST AVOID (`Law-4` Prohibitions):** Never use unweighted `1/n_i` CE with `1`-token random tasks; never trigger `ent_reg` on `eqW` progress or apply `0.02` `ent_reg` with `wd=0` to all heads; never claim sparse wall-clock decode wins at `width=128, N=4K` (`N*=35,575` bedrock wall -> keep exact fused BF16 graph for `4K` and `WD-CSD v6` for `width>=1024, N>=16K–128K`).
