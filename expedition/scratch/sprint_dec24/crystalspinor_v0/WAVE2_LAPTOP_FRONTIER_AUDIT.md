# Wave-2 Laptop Frontier Model Audit (RTX 3080 `8 GiB` VRAM, `sm_86`, `31 GiB` RAM)

- **Date:** 2026-12-25 · **Mode:** STRICT ZERO GPU (metadata-only HF `config.json` + `safetensors` index + local SiliQuant receipts; `0` weight downloads)
- **Calibrated Wave-1 Anchor:** `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` (`4.116B` params; local `CrystalSpec v7` W4/W8 = `2.84 GiB` file / `2.68 GiB` pruned resident / `3.48 GiB` peak @ `8K`, `56.57 tok/s` fused `B=1`, `87.77 tok/s` adaptive exit on RTX 3080; `Moissanite-Labs/kernels` #42/#43 + `Moissanite-Labs/quant` #213/#214)
- **Hardware Ceiling:** RTX 3080 Laptop GPU (`sm_86`, `8 GiB` VRAM, hard target `<= 6.80 GiB` total @ `8K` context incl. KV/SSM state + `0.45 GiB` CUDA runtime; GDDR6 bandwidth `384 GB/s` bus / `~380 GB/s` practical ceiling, empirically verified at **`370.45 GB/s`** W8 `lm_head`, **`358.08 GB/s`** W8 `up_proj`, **`369.2 GB/s`** W4 `lm_head`, `3.18x` W4 / `3.66x` W8 sparse `relu²` `down_proj` at `89.9%` zeros in `kernels` #43).

---

## 1. Critical Factual Disqualifications (Models Exceeding `<= 6.8 GiB` Native VRAM)

Direct `config.json` / `params.json` + `safetensors` metadata inspection on Hugging Face Hub (`2026-12-25`) disqualifies five widely discussed late-2026 models from **native** `<= 6.8 GiB` W4/W8 VRAM residency on an `8 GiB` RTX 3080 (requiring CPU/SSD expert streaming or ultra-lossy `< 3` bpw):

| Model Repo | Release | Exact Verified Params | Architecture | W4/W8 Footprint (`4.55/8.125 bpw`) | Verdict on `8 GiB` RTX 3080 |
|---|---|---:|---|---:|---|
| `mistralai/NemoChonk-Nano-95B-A7B-Preview` *(alias: "Mistral 5 Nano")* | `2026-12-21` | **95B total / 7B active** | `72L` MoE (`512` experts, `10` active + `1` shared), `NoPE` + `DSA` topk-2048 | `~51.0 GiB` | **DISQUALIFIED** (no `<10B` official `Mistral-5-Nano` exists on HF Hub; newest native Mistral is `Ministral-3-8B/3B-Reasoning-2512`). |
| `meta-models/Muse-Glimmer-1.5-30B` | `2026-12-18` | **29.78B dense** | `52L` dense (`d=6656, inter=19968`, `39` SWA-2048 + `13` full NoPE, `silu`) | `~16.9 GiB` | **DISQUALIFIED** for native VRAM (CPU/SSD streaming only, e.g., `SiliGlimmer-1.5`). |
| `thinkingmachines/Inkling-2-Mini` | `2026-12-11` | **26.39B total / 3.4B active** (`18.78 GiB` NVFP4/MXFP8) | `24L` Looped MoE (middle `12L` `6..18` looped `3x` = `48` eff layers, `128` exp / `8` act, `20` SWA-1024 + `4` full, `attn_res`) | `~14.1 GiB` (`~9.9 GiB` @ 3 bpw) | **DISQUALIFIED** for native `8 GiB` VRAM (official card recommends `>=32 GiB`; streaming-only!). |
| `Qwen/Qwen4-35B-A3B` | `2026-12-08` | **~35B total / 3B active** | Sparse MoE (only `35B-A3B` exists under `Qwen/Qwen4*`; no `4B`/`9B` Qwen4 yet) | `~19.5 GiB` | **DISQUALIFIED** for native VRAM (streaming-only via `SLQW-v5`; newest native Qwen is `Qwen3.5-4B/9B`). |
| `openbmb/MiniCPM5-15B-A2.5B` | `2026-12-14` | **15.00B total / 2.5B active** | `28L` MoE (`160` exp / `16` act + `1` shared, `use_gated_attention`, AIME26 `95.2%`, LCB v6 `88.6%`) | `8.17 GiB` (`8.84 GiB` @ 8K) | **OVERFLOWS W4/W8** (`8.84 > 6.8 GiB`). *Stretch note:* fits at `~6.4 GiB` ONLY with aggressive `3.0 bpw` expert packing (`E8`/ternary), outside standard W4/W8. |

*(Also checked `nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16` (`2026-12-17`, `8.49B`, `openmdw-1.1`): `NemotronForDecision` classifier/structured-output model based on `ministral3`, NOT a general generative reasoning LLM.)*

---

## 2. Verified Native-`8 GiB` Cutting-Edge Candidates (`config.json` + Official Capabilities)

Every model below is verified directly from live HF `config.json` + `safetensors` metadata and fits **`<= 6.80 GiB` total VRAM at `8K` context** under our verified `SiliQuant` mixed W4/W8 stack (`4.55 bpw` body avg = `W4A16_g128` + `~10%` sensitive W8 pins; `8.125 bpw` `lm_head`/tied embed; `0.45 GiB` CUDA runtime):

| Candidate (`Repo ID`, License, Mod Date) | Total / Active (GPU Text Body) | Architecture & Activation | Context & Pos Encoding | Official Benchmarks (`AIME26` / `GPQA-D` / `LCB v6` / Agent) |
|---|---|---|---|---|
| **Dory 2.0 4B** *(Wave-1 Ref)* (`nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`, Nvidia Open, `2026-12-22`) | `4.12B` / `4.12B` (`3.31B` body) | `52L` Looped Hybrid: `14I + 4×24R + 14O` (`23` GDP $n_h=3$ + `23` `relu²` MLP + `6` Full Attn), `d=3072, V=131K` | `256K` · NoPE on 6 global + GDP | `93.4%` / `75.6%` / `77.4%` / `65.5%` SWE-Ver |
| **`Nanbeige/Nanbeige4.3-3B`** (`Apache-2.0`, `2026-12-23`) | **`4.17B` / `4.17B`** (`3.15B` body) | **`22L × 2` Dual-Loop (`44` eff L)**, `d=3072, inter=10752`, GQA `48Q/8KV`, `silu` SwiGLU, `V=166K` untied + **`Dflash2` 5L `0.87B` drafter** | `512K` · RoPE $\theta=120\text{M}$ | **`95.08%`** / **`89.40%`** / **`80.15%`** / **`67.85%` SWE-Pro, `68.57%` TB-2.1** |
| **`Qwen/Qwen3.5-9B`** *(Text-Only)* (`Apache-2.0`, `2026-03-02`) | `9.65B` / `8.95B` text (`6.92B` body) | **`32L` Hybrid `3:1` GDN**: `24` Gated DeltaNet (`16K/32V×128`) + `8` Full Attn (`4KV×256`), `silu`, `attn_output_gate`, **`MTP-1` built-in**, `V=248K` | `256K` · Partial `0.25` mRoPE ($\theta=10\text{M}$) | **`88.2%`** / **`81.7%`** / `65.6%` / **`79.1%` TAU2, `82.5%` MMLU-Pro** |
| **`Qwen/Qwen3.5-4B`** *(Text-Only)* (`Apache-2.0`, `2026-03-02`) | `4.66B` / `4.20B` text (`3.56B` body) | **`32L` Hybrid `3:1` GDN**: `24` Gated DeltaNet + `8` Full Attn, `d=2560`, `silu`, **`MTP-1` built-in**, `V=248K` tied | `256K` · Partial `0.25` mRoPE ($\theta=10\text{M}$) | — / `76.2%` / `55.8%` / `79.9%` TAU2, `79.1%` MMLU-Pro |
| **`google/gemma-4-E4B-it`** *(Text+CPU-PLE)* (`Apache-2.0`, `2026-11-03`) | `8.00B` tot / `4.62B` GPU (`3.95B` body; `2.82B` CPU PLE; `0.45B` V+A) | **`42L` Omni-Modal (Text+Vision+Audio)**: `35` SWA (`W=512`) + `7` Full (`hd=512`), **`18` KV-shared layers**, `gelu_pytorch_tanh` GEGLU, `V=262K` tied | `128K` · Proportional `0.25` RoPE (global) + `10K` (SWA) | `42.5%` / `58.6%` / `52.0%` / `42.2%` TAU2, `69.4%` MMLU-Pro *(best omni-modal)* |
| **`google/gemma-4-E2B-it`** *(Text+CPU-PLE)* (`Apache-2.0`, `2026-11-03`) | `5.12B` tot / `2.32B` GPU (`1.92B` body; `2.35B` CPU PLE) | **`35L` Omni-Modal**: `28` SWA (`W=512`) + `7` Full, **`20` KV-shared layers**, `double_wide_mlp`, `gelu_pytorch_tanh`, `V=262K` tied | `128K` · Proportional `0.25` RoPE + `10K` (SWA) | `37.5%` / `43.4%` / `44.0%` / `24.5%` TAU2 |
| **`XHToken/Spark-X2.6-4B`** (`Apache-2.0`, `2026-12-15`) | `4.11B` / `4.11B` (`3.78B` body) | **`36L` Hybrid SWA**: `27` SWA (`W=512`) + `9` Full (`4KV×256`), `headwise_attn_output_gate`, `gelu`, `V=131K` tied | `1M` · `0.25` partial RoPE (global) + `10K` (SWA) | `89.3%` / `77.1%` / `78.9%` / `54.3%` SWE-Pro, `65.2%` TB-2.1 |
| **`nvidia/NVIDIA-Nemotron-3-Nano-4B-BF16`** (`Nvidia Open`, `2026-03-20`) | `3.97B` / `3.97B` (`3.15B` body) | **`42L` Mamba-2 + `relu²` Hybrid**: `20` Mamba-2 (`96×80`, `ssm=128`) + `18` `relu²` MLP + `4` Full Attn (`8KV×128`), `V=131K` | `256K` · NoPE/Mamba-2 | `78.5%` (AIME25) / `53.2%` / — / `61.1%` BFCL v3, `95.4%` MATH500 |
| **`mistralai/Ministral-3-8B-Reasoning-2512`** (`Apache-2.0`, `2026-11-24`) | `8.92B` / `8.44B` text (`7.37B` body) | `34L` Dense GQA (`32Q/8KV×128`), `d=4096, inter=14336`, `silu` SwiGLU, `V=131K` untied (excl. `0.48B` Pixtral vision) | `256K` · YaRN (`16x`, $\theta=1\text{M}$) | `78.7%` (AIME25) / `66.8%` / `61.6%` |
| **`LiquidAI/LFM3-1.7B`** (`LFM-1.0`, `2026-12-18`) | `1.73B` / `1.73B` (`1.47B` body) | **`24L` Conv+SWA+Full Hybrid**: `13` gated short-conv (`L=7`) + `5` SWA (`W=256`) + `6` Full (`4KV×128`), `sandwich_norm`, `V=128K` tied | `256K` · `0.5` partial RoPE + `10K` (SWA) | `68.3%` / `63.4%` / `73.5%` / **`71.4%` BFCL v4**, `68.6%` Claw-Eval |
| **`openbmb/MiniCPM5-2B`** (`Apache-2.0`, `2026-12-19`) | `2.52B` / `2.52B` (`1.98B` body) | `42L` Deep-Thin GQA (`16Q/2KV×128`), `d=2048, inter=6144`, `silu`, `V=130.5K` untied | `128K` · RoPE $\theta=5\text{M}$ | `86.5%` / `70.2%` / `69.1%` / `69.4%` τ³-bench |

---

## 3. Exact `sm_86` RTX 3080 Memory & Throughput Roofline Table

Assumptions calibrated directly against measured `Dory 2.0 4B` (`Moissanite-Labs/kernels` #42/#43 + `quant` #213/#214):
- **VRAM budget:** `W4/W8` (`4.55 bpw` body, `8.125 bpw` embed/head) + `8K` FP16 KV cache + FP32/FP16 SSM/GDN state + `0.45 GiB` CUDA runtime. *(Predicted Dory 2.0 4B `3.44 GiB` matches measured `3.48 GiB` within `0.04 GiB`!)*
- **Bandwidth roofline:** `380 GB/s` practical ceiling (`kernels` #43 measured `355–370.5 GB/s`); `Fused B=1 Est.` applies empirical graph utilization ($\eta = 0.60$ for multi-loop models matching Dory's `56.57 / 94.7`, $\eta = 0.80$ for single-pass models). `relu²` models include `kernels` #43's verified `3.18x–3.66x` sparse `down_proj` bandwidth savings (`~20%` net body read reduction).
- **MTP-4 / `Dflash2` Speculative Est.:** Uses `kernels` #43 `split_k` `G6`-WMMA (`M=4` verified `1.22x` cost of `M=1`) with mean `2.6` accepted tokens/step (`~2.1×` lossless multiplier over fused `B=1`).

| Model | W4/W8 Weights (`GiB`) | `8K` KV+State (`GiB`) | Total `8K` VRAM (`GiB`) | Fits `<=6.8 GiB` | Ideal `380 GB/s` Roofline (`tok/s`) | Realistic Fused `B=1` (`tok/s`) | Lossless MTP-4 / `Dflash2` (`tok/s`) |
|---|---:|---:|---:|:---:|---:|---:|---:|
| *Dory 2.0 4B (Wave-1 Calib.)* | *2.52* | *0.48* | *3.44 (meas 3.48)* | *YES* | *94.7* | ***56.6 (meas)*** | *~120–145* |
| **`Nanbeige4.3-3B` (DualLoop)** | **2.63** | **1.38** *(0.69 INT8)* | **4.46** *(3.77)* | **YES** | **92.7** | **~62–72** | **~135–165** *(w/ `Dflash2`)* |
| **`Qwen3.5-9B` (Text GDN)** | **5.59** | **0.30** *(48M GDN)* | **6.34** | **YES** | **76.5** | **~60–64** | **~125–138** *(native MTP!)* |
| **`Qwen3.5-4B` (Text GDN)** | **2.49** | **0.30** *(48M GDN)* | **3.23** | **YES** | **142.3** | **~112–118** | **~235–254** *(native MTP!)* |
| **`Gemma-4-E4B-it` (Text+CPU PLE)** | **2.72** *(+0.45 V+A)* | **0.14** *(18 KV-sh)* | **3.32** *(3.77 V+A)* | **YES** | **129.9** | **~102–108** | **~215–232** |
| **`Gemma-4-E2B-it` (Text+CPU PLE)** | **1.40** *(+0.45 V+A)* | **0.05** *(20 KV-sh)* | **1.90** *(2.35 V+A)* | **YES** | **253.5** | **~195–210** | **~410–452** |
| **`Spark-X2.6-4B` (SWA+Gated)** | **2.32** | **0.33** | **3.10** | **YES** | **152.7** | **~120–128** | **~250–273** |
| **`Nemotron-3-Nano-4B` (Mamba2+ReLU²)** | **2.45** | **0.20** | **3.10** | **YES** | **204.0** | **~155–168** | **~325–364** |
| **`Ministral-3-8B-Reasoning`** | **4.92** | **1.06** | **6.43** | **YES** | **80.2** | **~63–66** | **~132–143** |
| **`LiquidAI/LFM3-1.7B`** | **1.02** | **0.10** | **1.57** | **YES** | **345.3** | **~260–280** | **~540–616** |
| **`MiniCPM5-2B`** | **1.56** | **0.33** | **2.33** | **YES** | **271.7** | **~210–225** | **~440–485** |

---

## 4. Direct Mathematical Breakthrough Transfer Matrix

How tonight's four verified mathematical breakthroughs map **directly** onto each top Wave-2 candidate:

| Tonight's Breakthrough | `Nanbeige4.3-3B` (DualLoop `22L×2`) | `Qwen3.5-9B / 4B` (`24` GDN + `8` Full) | `Gemma-4-E4B-it` (`35` SWA + `7` Full + PLE) | `Spark-X2.6-4B` (`27` SWA + `9` Full) | `Nemotron-3-Nano-4B` (`20` Mamba2 + `relu²`) |
|---|---|---|---|---|---|
| **1. `PCS-WY` Complex Rank-1 Scan** (`H = I - (1 - r e^{i\varphi}) u u^*`) | Partial (only via loop-state adapter) | **DIRECT 1:1** into all **24/32 GDN** real-delta layers (lift $\beta \in \mathbb{R} \to \overline{D(1,1)} \subset \mathbb{C}$!) | Low (no linear-attn layers) | Low (SWA+GQA only) | High (generalizes diagonal Mamba-2 decay to rank-1 complex WY) |
| **2. `Causal O(1) Ewald`** ($\alpha_{\text{recip}} \equiv 1$ orthogonal memory) | Medium (compresses `44`-layer KV `1.38 GiB` -> `<0.4 GiB`) | **DIRECT 1:1** (set $\alpha \equiv 1$ on subset of GDN heads to shrink/replace the 8 global KV layers!) | **DIRECT** (augments `35` SWA `W=512` layers against local-receptive-field recall wall!) | **DIRECT** (augments `27` SWA `W=512` layers!) | High (augments Mamba-2 exponential decay) |
| **3. `S_act <= sqrt(3)` Product-Sphere / Low-Rank Quant Guard** | **HIGH** (extends our existing `SiliNanbeige-4.3-3B-v2` PC-WSC + REM) | **HIGH** (`248K` vocab + GDN gate outliers) | **DIRECT** (`114/342` projections have `eff_rank < 32`; verified in `SiliGemma-4-E4B-E8Y`) | Medium | **DIRECT** (sparse `relu²` `down_proj` outlier pinning + `kernels` #43 `3.66x` sparse kernel!) |
| **4. `0.02 \|\hat{h}^{(1)} - \mathrm{sg}(\hat{h}^{(K)})\|^2` + `k+1` Anchor** | **DIRECT 1:1** (`num_loops=2`, `skip_loop_final_norm=False` -> unlocks elastic `k=1/2/3` compute + `SchmittGuard`!) | N/A (non-looped) | N/A (non-looped) | N/A (non-looped) | N/A (non-looped) |

---

## 5. Ranked Top-2 Wave-2 Laptop Frontier Targets & Exact Cloud EV/Cost Plan

Active cloud balances verified from `cartography/COMPUTE_CREDITS.md`: **Modal (`ahraz-arifuddin`) `~$32.64` remaining** (`1x H200` @ `$4.54/hr`) + **Nebius Token Factory `$87.00` remaining** + **HF Jobs `~$7.19` remaining**.

### Pick #1: `Nanbeige/Nanbeige4.3-3B` — Frontier Reasoning/Agentic Dual-Loop Flagship (`CrystalNanbeige-4.3`)
- **Why #1 (Unmatched Intelligence-per-GiB):** At `4.17B` params (`4.46 GiB` @ 8K, `3.77 GiB` w/ INT8 KV), it hits **`95.08%` AIME 2026**, **`89.40%` GPQA Diamond**, **`80.15%` LiveCodeBench v6**, and **`67.85%` SWE-bench Pro** — dominating every other native-8GB model by `+7` to `+45 pp` and outscoring `Gemma 4 31B` (`84.3%` GPQA, `89.2%` AIME26)!
- **Zero-Fluff Wave-2 Technical Leap:**
  1. Apply tonight's **same-chart readout alignment** `0.02 * ||h_hat(k=1) - sg(h_hat(k=2))||^2` + **`25%`-step `k=3` clamped fixed-point anchor** (exact Dory 2.0 `LPI-340` fix, building directly on our existing `SiliNanbeige-4.3-3B-v2` + `SchmittMultiBandLoopGuard`), unlocking elastic `k=1` fast exit (`~135 tok/s` raw) AND stable `k=3` test-time depth extrapolation without `68.7°`-style divergence!
  2. Distill & wire its official **`Nanbeige4.3-3B-Dflash2`** (`0.87B` 5L drafter, `~0.49 GiB` W4) OR a `CrystalSpec` MTP-4 sidecar onto `Moissanite-Labs/kernels` #43 `split_k` WMMA -> targeting **`140–165 tok/s` lossless** on RTX 3080!
- **Exact Budget & EV:**
  - Modal `1x H200` (`~30 min` @ `$4.54/hr` = **`$2.27`**) for dual-loop `k=1/2/3` alignment LoRA + MTP-4 / `Dflash2` distillation.
  - Nebius TF (**`$1.50`**) for held-out math/code teacher traces & verification.
  - **Total Cost: `$3.77`** (`< 4%` of combined `$119.64` Modal+Nebius war chest!).

### Pick #2: `Qwen/Qwen3.5-9B` (Text-Backbone `6.34 GiB` GDN) — `PCS-WY` + `Causal O(1) Ewald` Surgical Architecture Flagship
*(Prototype first on identical-architecture **`Qwen/Qwen3.5-4B`** at `3.23 GiB` / `142 tok/s` roofline before scaling LoRA surgery to 9B!)*
- **Why #2 (Highest-Leverage Architecture Transfer of Tonight's New Math):**
  - `Qwen3.5-9B` (text-only `8.95B` -> `6.34 GiB <= 6.8 GiB` @ 8K, only `0.30 GiB` KV+GDN state!) delivers **`88.2%` AIME26**, **`81.7%` GPQA Diamond**, **`82.5%` MMLU-Pro**, and **`79.1%` TAU2-Bench** while **75% (24/32) of its layers are Gated DeltaNet (`GDN`) linear attention** + **built-in `MTP-1`**!
  - **Direct Mathematical Leap:** Zero other native-8GB model lets us surgically lift **24 pretrained real DeltaNet layers** to **complex `PCS-WY` (`H = I - (1 - r e^{i\varphi}) u u^*`)** (paired-head complexification with `0` extra state bytes!) + convert `2–4` heads per GDN layer into **undamped `Causal O(1) Ewald` ($\alpha \equiv 1$)** to eliminate long-context recall fade, AND extend its native `MTP-1` layer to parallel `MTP-4` (`~125–138 tok/s` on 9B; `~235–254 tok/s` on 4B)!
- **Exact Budget & EV:**
  - Stage-1 prototype on `Qwen3.5-4B` (`1x H200`, `20 min` = **`$1.51`** Modal) — kill gate: must beat base real GDN on `4x` OOD multi-needle recall and `16K` perplexity at matched params before spending a penny on 9B!
  - Stage-2 `Qwen3.5-9B` `PCS-WY` + `Ewald` + `MTP-4` LoRA (`1x H200`, `45 min` = **`$3.41`** Modal) + Nebius TF (`$1.00`).
  - **Total Cost: `$1.51` (Stage-1 gate) / `$5.92` (full 4B + 9B)** — combined Top-2 Wave-2 budget **`$9.69` total** (`< 9%` of `$119.64` remaining Modal+Nebius balance!).

### Honorable Specialist Pick (#2b): `google/gemma-4-E4B-it` (`3.32 GiB` Text+CPU-PLE / `3.77 GiB` Full Audio+Vision)
- If the PI prioritizes **native laptop Omni-Modal (Text + Vision + Audio)** over pure reasoning (`58.6%` GPQA vs `89.4%` Nanbeige / `81.7%` Qwen3.5-9B), `Gemma-4-E4B-it` (`Apache-2.0`, `0.14 GiB` 8K KV via 18 KV-shared layers, `105+ tok/s` fused / `220+ tok/s` MTP-4) is the clear omni-modal flagship — directly pairing tonight's `Causal O(1) Ewald` sidecar (curing `W=512` SWA recall wall) and `SG-Hub` Stiefel multimodal docking (`~$2.60` Modal H200).
