# W18-HF-BLUEPRINT-V2 — Dual-Target Consumer HF Flagship Roadmap: RTX 3080 (8 GB) + Apple Silicon M1 Max

**Date:** 2026-12-20 · **Operator:** `opencode/subq-savant-1.4-free` · **Directive:** `LPI-225`
**Mode:** 100% read-only. Nothing was uploaded, moved, renamed, edited or deleted on the Hugging Face Hub or GitHub, and no cloud credits were spent.
**Lineup (LPI-225):** Gemma 4 only (Gemma 3 dropped) · Muse Glimmer 1.5 30B · Inkling 2 Mini · Mistral 5 Nano (M1 Max only) · Qwen4-35B-A3B · optional Devstral-Small-2-24B.
**Evidence files (this campaign):** `w18_hf_v2_scout.json` (model metadata), `w18_hf_v2_configs.json` (live config.json / params.json), `w18_hf_v2_quants.json` (existing quant file listings), `w18_v2_memory_math_table.md` (exact `Fraction` arithmetic output). Scripts: `scout_w18_hf_v2.py`, `scout_w18_hf_v2_quants.py`, `w18_v2_memory_math.py`.

---

## 0. Hardware grounding and conventions

| Node | Verified fact | Source |
|---|---|---|
| RTX 3080 | **NVIDIA GeForce RTX 3080 Laptop GPU, 8192 MiB (8 GiB), compute capability 8.6 (`sm_86`)** | live `nvidia-smi` on this machine |
| M1 Max | **64 GiB unified memory, ~400 GB/s** (the recorded Raz machine) | `track-s100.../s100_tokenpage_handoff_oracle.py:796`, `track-s99.../s99_optifab_convergence_oracle.py:338` |
| M1 Max 32 GB | covered by directive; **~24 GiB safe wired Metal budget** | LPI-225 (default assumption, not a machine record) |
| M1 Max 64 GB | **~48 GiB safe wired Metal budget** | LPI-225 + 64 GiB machine record |

A 32 GB M1 Max appears in the tree only as a peer benchmark host (`notes/portals_wave14_2026_11_26/sybil_sop9_deep.txt`), so the primary machine is 64 GB; the 32 GB column is a design target as directed.

**Conventions.** 1 GiB = 2^30 B, 1 MiB = 2^20 B. The RTX 3080 budget is **8192 MiB total**, with the PI's **≤ 7.2 GiB peak** target (87.9% of VRAM) for pure-GPU zero-offload. Every table number in §2 is exact `Fraction` arithmetic from `w18_v2_memory_math.py` (no floats in results). Peak model: `weights + KV(ctx) + runtime_reserve(ctx)`, where the reserve (0.35 GiB at 4K, +0.10 GiB per extra 4K, i.e. 0.75 GiB at 32K) is a **documented planning assumption** covering CUDA/Metal context, compute buffers and allocator slack — it is not a measurement. KV bytes/token/layer = `2 × n_kv_heads × head_dim × dtype_bytes`; sliding layers cap at `min(ctx, window)`; hybrid linear layers hold a constant recurrent state instead of a growing KV.

---

## 1. Live Hugging Face availability (every ID and count from the live API)

| # | Flagship | Verified repo ID(s) | Live params (safetensors) | Dtypes / bytes on disk | License | Stock runtime support |
|---|---|---|---|---:|---|---|
| 1 | **Gemma 4 E2B** | `google/gemma-4-E2B-it` | **5,123,178,051** | BF16, 10.28 GB | `apache-2.0` | llama.cpp (ggml-org GGUF), mlx-lm (`gemma4`), transformers |
| 1 | **Gemma 4 E4B** | `google/gemma-4-E4B-it` | **7,996,156,490** | BF16, 16.02 GB | `apache-2.0` | same |
| 1 | **Gemma 4 26B-A4B** | `google/gemma-4-26B-A4B-it` | **25,805,936,206** | BF16, 51.64 GB | `apache-2.0` | same |
| 1 | **Gemma 4 31B** | `google/gemma-4-31B-it` | **31,273,088,876** | BF16, 62.58 GB | `apache-2.0` | same |
| 2 | **Muse Glimmer 1.5 30B** | `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` | **29,776,626,688** logical (W18-GAP1 census); live packed file reports 16,008,446,976 stored tensors (dyadic packing expands) | dyadic custom | `apache-2.0` | llama.cpp (`src/models/muse-glimmer.cpp` exists upstream); no stock MLX module found |
| 3 | **Inkling 2 Mini** | `thinkingmachines/Inkling-2-Mini` | **26,388,646,440** | F32/BF16/FP8/U8 mixed, NVFP4-quantized, 20.19 GB | `apache-2.0` | llama.cpp (ggml-org GGUF); **no `inkling2` module in mlx-lm** |
| 4 | **Mistral 5 Nano** | `mistralai/NemoChonk-Nano-95B-A7B-Preview` (`mistralai/Mistral-5-Nano-95B-A7B` redirects here) | **95.2B total / 6.7B active** (README; no HF safetensors index, `params.json` + consolidated shards) | MXFP4 experts, 58.98 GiB | `other` — Mistral 5 Ecosystem Open-Weight License | llama.cpp (ggml-org GGUF); **no `nemochonk` module in mlx-lm** |
| 5 | **Qwen4-35B-A3B** | `Qwen/Qwen4-35B-A3B` | **56,823,261,843** (live metadata; the repo *name* says 35B-A3B) | BF16+I64, 113.68 GB | `apache-2.0` | llama.cpp (ggml-org GGUF); mlx-lm has an experimental `qwen4_exp` package |
| 6 | Devstral-Small-2-24B | `mistralai/Devstral-Small-2-24B-Instruct-2512` | **24,011,361,280** | BF16/FP8, 51.62 GB | `apache-2.0` | llama.cpp (ggml-org GGUF), mlx-lm (`mistral3`), mlx-community 4-bit exists |

**Architecture facts from the live configs (no guessing):**

| Model | Layers | Hidden | Heads (Q/KV) | head_dim | Experts | Context | Attention structure |
|---|---:|---:|---:|---:|---|---:|---|
| Gemma 4 E2B-it | 35 | 1536 | 8 / 1 | 256 | dense | 131,072 | sliding 512 ×29 + full ×6, `num_kv_shared_layers=20`, vocab 262,144 |
| Gemma 4 E4B-it | 42 | 2560 | 8 / 2 | 256 | dense | 131,072 | sliding 512 ×35 + full ×7, KV shared 18 |
| Gemma 4 26B-A4B-it | 30 | 2816 | 16 / 8 | 256 | 128, top-k not 1 (A4B) | 262,144 | sliding 1024 ×24 + full ×6, MoE 704 |
| Gemma 4 31B-it | 60 | 5376 | 32 / 16 | 256 | dense | 262,144 | sliding 1024 ×48 + full ×12 |
| Inkling 2 Mini | 24 (core 6–18 ×3 loop) | 2304 | 24 / 8 | 128 | 128 routed, top-8, 0 shared | 1,048,576 | sliding 1024 ×20 + global ×4; rel extent 1024; MTP 3-layer |
| Mistral 5 Nano | 72 | 3072 | 16 / **1** | 256 | 512, top-10 + 1 shared | 1,048,576 | hybrid pattern (28 `E` attention layers literal) + DSA top-2048, fp8 KV |
| Qwen4-35B-A3B | 40 | 2048 | 16 / 2 | 256 | 256, top-8 + shared | 1,048,576 | 3 linear-attention + 1 full attention per block (10 full) |
| Devstral-Small-2 | 40 | 5120 | 32 / 8 | 128 | dense | 393,216 | full attention, vocab 131,072 |

**Honest availability notes.**
- Every base checkpoint is public and ungated on HF today. No flagship needed the "not yet open-weight" disclaimer.
- The Mistral 5 Nano base has **no safetensors index**; its 95.2B/6.7B figures are the model card's, and its 58.98 GiB is the exact sum of the live sibling sizes.
- The Qwen4 name says 35B-A3B but live safetensors metadata says **56.82B total**. The A3B active figure comes from the name/config routing and is not independently verifiable from Hub metadata alone. All byte math below uses the live 56.82B (conservative).
- Inkling 2 Mini's "base" repo is already **NVFP4-quantized** (`quantization_config: modelopt/NVFP4`), so any new quant starts from a quantized checkpoint.

---

## 2. Exact budgets (RTX 3080 8 GB · M1 Max 32/64 GB)

### 2.1 KV cache at 4K and 32K (F16 KV unless noted; exact)

| Model | KV B/token/layer | KV @4K | KV @32K | @32K Q8_0 | @32K Q4_0 |
|---|---:|---:|---:|---:|---:|
| Gemma 4 E2B-it | 1024 | 38.5 MiB | 206.5 MiB | 103.2 MiB | 51.6 MiB |
| Gemma 4 E4B-it | 2048 | 91.0 MiB | 483.0 MiB | 241.5 MiB | 120.8 MiB |
| Gemma 4 26B-A4B | 8192 | 384.0 MiB | 1728.0 MiB | 864.0 MiB | 432.0 MiB |
| Gemma 4 31B | 16384 | 1536.0 MiB | 6912.0 MiB | 3456.0 MiB | 1728.0 MiB |
| Inkling 2 Mini | 4096 | 144.0 MiB | 592.0 MiB | 296.0 MiB | 148.0 MiB |
| Mistral 5 Nano | 512 (+512 idx) | 112+112 MiB | 896+896 MiB | 448+448 MiB | 224+224 MiB |
| Qwen4-35B-A3B | 2048 (full layers only) | 80.0 MiB | 640.0 MiB | 320.0 MiB | 160.0 MiB |
| Devstral-Small-2 | 4096 | 640.0 MiB | 5120.0 MiB | 2560.0 MiB | 1280.0 MiB |

Notes: Gemma 4 sliding layers cap at 512/1024 tokens, so only its 6/7/6/12 full layers grow with context (KV sharing on E2B/E4B can only reduce these numbers further). Qwen4's 30 linear-attention layers hold a constant state instead (≈ 63 MiB total at fp32, included in §2.2). Mistral 5 Nano: the `hybrid_layer_pattern` string has 60 letters (32 M + 28 E) but `n_layers=72`; the exact mapping of the remaining 12 layers is not published, so 28 is a lower bound and 40 an upper bound (upper: Q8 KV @32K = 640+640 MiB). Its indexer column assumes 4 heads × 128 dim fp8 keys are cached per attention layer.

### 2.2 Max uniform weight bpw that fits (exact, incl. KV and reserve)

| Model | RTX 3080 8 GB (7.2 GiB) 4K / 32K | RTX 3080 10 GB 4K | RTX 3080 12 GB 4K | M1 Max 32 GB 4K / 32K | M1 Max 64 GB 4K / 32K |
|---|---:|---:|---:|---:|---:|
| Gemma 4 E2B-it | **11.42 / 9.97** | 14.44 | 17.45 | 39.59 / 38.14 | 79.83 / 78.38 |
| Gemma 4 E4B-it | **7.26 / 6.09** | 9.19 | 11.13 | 25.31 / 24.14 | 51.09 / 49.92 |
| Gemma 4 26B-A4B | **2.15 / 1.48** | 2.75 | 3.35 | 7.74 / 7.07 | 15.73 / 15.06 |
| Gemma 4 31B | **1.46 / none** | 1.96 | 2.45 | 6.08 / 4.44 | 12.67 / 11.04 |
| Muse Glimmer 1.5 | **1.97 / 1.77** | 2.49 | 3.01 | 6.82 / 6.62 | 13.74 / 13.54 |
| Inkling 2 Mini | **2.18 / 1.81** | 2.76 | 3.35 | 7.65 / 7.28 | 15.46 / 15.09 |
| Mistral 5 Nano | **0.59 / 0.39 (impossible)** | 0.76 | 0.92 | 2.11 / 1.91 | 4.27 / 4.07 |
| Qwen4-35B-A3B | **1.01 / 0.82 (impossible)** | 1.28 | 1.55 | 3.55 / 3.36 | 7.18 / 6.99 |
| Devstral-Small-2 | **2.22 / 0.41** | 2.87 | 3.51 | 8.23 / 6.42 | 16.82 / 15.00 |

Reading: a number below ~2 bpw means the model cannot be served on that device at useful quality as a pure-GPU load; a number above 8 means even Q8/BF16 fits. The 10/12 GB columns use 90% of 10240/12288 MiB at 4K.

### 2.3 The 8 GB RTX 3080 (laptop) is the binding constraint

The machine has **8192 MiB**, so the 7.2 GiB target leaves **~992 MiB** for everything that is not weights: KV + compute buffers + context. The table above is why the lineup splits cleanly into three classes:

1. **Comfortable on 8 GB at full quality:** Gemma 4 E2B (Q8 fits even at 32K).
2. **Fits at 5–6 bit or 2 bit with real tradeoffs:** Gemma 4 E4B, Inkling 2 Mini, Muse Glimmer 1.5, Devstral 24B (2-bit only).
3. **Physically cannot fit pure:** Gemma 4 31B, Mistral 5 Nano, Qwen4-35B-A3B (and Gemma 4 26B-A4B above ~2.1 bpw).

---

## 3. Flagship blueprints

Method shared by every build (Moissanite stack inside 100% stock formats): exact gauge folds `G1` (zero-centered RMSNorm) / `G2` (global-NoPE Hadamard) / `D_v` (gated attention) baked into ordinary tensors; **PC-WSC Hessian-conditioned imatrix** with the **full-Σ_a Kronecker weighting** (W18-BRIDGE1 B4 proved the diagonal Σ_a proxy *reverses* the true risk ranking); pure-`Fraction` Pareto per-tensor bit allocation using the **Proposition-1 4:1 exchange criterion `S_1 > 4 S_2`** (one extra bit must buy ≥4× error reduction); 0.35–1.00 clipping grid on late-layer `W_down` (W18-A5C best α = 0.5321); DRQ integer codes written into ordinary K-quant blocks; `k_proj`/`v_proj` and the KV cache kept at ≥Q8. Measured anchor (W18-A5C, 3× R4 byte-identical, merged JSON `9bc77e74`): 2-bit KL **0.6176 → 0.1269 (4.87×)** base and **0.6362 → 0.1254 (5.07×)** instruct. At 4-bit the expected gain is smaller; the gate below is what decides it.

### 3.1 Gemma 4 (E2B / E4B / 26B-A4B / 31B) — the 8 GB flagship

**Why it is #1:** the family is apache-2.0, fully multimodal, supported by every stock runtime, and has the highest live demand (E2B-it 2,419,933 · E4B-it 3,273,732 · 26B-A4B 2,902,039 · 31B 4,883,611 base downloads; ggml-org E2B GGUF 465,838; lmstudio MLX E2B 4-bit 208,805).

**RTX 3080 8 GB sweet spot: `Gemma-4-E2B-it` at Q8_0** (ggml file 4.63 GiB measured + Q8 mmproj 0.52 GiB) → exact peak ≈ **5.16 GiB at 4K / 5.72 GiB at 32K text-only, 6.24 GiB with vision**, comfortably inside 7.2 GiB. The only reason to drop to Q6_K is batch/vision headroom. **Second pick: E4B-it at Q6_K** (≈ 6.11 GiB weights) → ≈ **6.55 GiB peak at 4K**, but only Q5_K_M fits at 32K (max 6.09 bpw). **26B-A4B:** pure-GPU max is 2.15 bpw at 4K; the honest 8 GB build is a **hybrid** (`-ot` routed experts on CPU, attention + shared expert + embeddings on GPU at Q6) with active-expert traffic ≈ 4B×4 bpw/8 ≈ 2 GiB/token → ~12 tok/s DDR ceiling, **realistic 5–8 tok/s**. **31B:** max 1.46 bpw at 4K → no pure-GPU build; dense hybrid reads all 31B/token → **< 2 tok/s**, defer.

**M1 Max 32 GB (24 GiB) sweet spot:** `Gemma-4-26B-A4B-it` at Q6_K (≈ 19.7 GiB weights, exact peak ≈ **20.25 GiB at 4K with Q8 KV**) or `31B-it` at Q4_0 (16.76 GiB measured, peak ≈ **17.86 GiB at 4K with Q8 KV**; at 32K the max is 4.44 bpw with F16 KV, 5.44 with Q8 KV, 5.9 with Q4 KV). E2B/E4B run at full precision with huge headroom.
**M1 Max 64 GB (48 GiB) sweet spot:** `31B-it` at Q8_0 (30.39 GiB measured, peak ≈ 34 GiB with 32K Q8 KV) and `26B-A4B` at Q8_0 (25.02 GiB). BF16 31B (57.20 GiB) does not fit 48 GiB.

**Builds:** E2B GGUF+MLX (primary), E4B GGUF+MLX, 26B-A4B GGUF+MLX, 31B GGUF+MLX. **Gate:** matched bytes ±0.5% vs stock `llama-quantize` Q8_0/Q6_K/Q4_K_M (SHA-256 recorded); mean KL ratio ≤ 0.80 with 95% paired-bootstrap UB < 0.90 on WikiText-2 32K + 8K Python + 12 reasoning prompts; ≤ 1 pp GSM8K-200/MATH-500/HumanEval+; tok/s ≥ 0.95×; measured peak ≤ 7.2 GiB on the 3080 / reported for M1 Max.

### 3.2 Muse Glimmer 1.5 (30B, 29.776B census)

**RTX 3080 8 GB:** exact max is **1.97 bpw at 4K / 1.77 at 32K** → the pure-GPU build is a text-only ~1.9 bpw artifact (peak 7.28 GiB at 2.0 bpw already exceeds 7.2). V1's "2 bpw edge" is confirmed and sharpened: it does **not** meet the 7.2 GiB target at 2 bits. Recommended 8 GB recipe: **hybrid GGUF** with experts/MLP on CPU at Q4 and attention on GPU, or accept the 2-bit artifact only at 4K. On 10/12 GB cards: 2.49/3.01 bpw are real tiers.
**M1 Max 32 GB:** Q6_K (22.75 GiB weights, exact peak ≈ **23.14 GiB at 4K**, ~40 MiB KV; 6.82 bpw max at 4K). **M1 Max 64 GB:** Q8_0 (27.73 GiB) with room for 32K KV; even 8-bit is only 13.74 bpw max. **Baseline to beat:** the existing `Muse-Glimmer-30B-SLQW-v5-8GB-mlabs` custom engine (133 dl) and the zero-download dyadic release. **Stock runtimes:** llama.cpp GGUF; no stock MLX module was found, so MLX is out unless upstream adds one.

### 3.3 Inkling 2 Mini (26.389B, 128 experts / top-8, loop core 6–18 ×3, 1M ctx)

**Existing community quants (live):** unsloth `UD-IQ1_S` 7.23 GiB (2.35 bpw), `UD-IQ2_XXS` 7.90, `UD-Q2_K_XL` 8.51, `UD-Q3_K_XL` 12.70, `UD-Q4_K_M` 15.47, `UD-Q8_K_XL` 21.30; ggml-org `IQ4_NL` 16.42, `NVFP4` 16.42, `Q8_0` 25.91, `BF16` 48.64; lmstudio MLX-4bit 16.10 / MLX-8bit 16.84 (LM Studio's own MLX runtime; no `inkling2` module in mlx-lm).

**RTX 3080 8 GB:** exact max **2.18 bpw at 4K** → even the smallest existing stock quant (7.23 GiB @ 2.35) misses the 7.2 GiB target. Our pure build: ~2.05 bpw text-only at 4K (peak ≈ **6.79 GiB**). **Better 8 GB recipe: hybrid `-ot`** — experts (≈ 24.5B of the 26.4B params by config arithmetic, 8/128 active) on CPU at Q4 ≈ 12.3 GiB RAM, dense/attention on GPU at Q6; active-expert read ≈ 0.77 GiB/token × 3 loop passes → ~10 tok/s DDR ceiling, **realistic 3–6 tok/s**.
**M1 Max 32 GB:** Q6_K (≈ 20.16 GiB weights, exact peak ≈ **20.65 GiB at 4K** with F16 KV; max 7.65). **M1 Max 64 GB:** Q8_0 (25.91 GiB measured) + mmproj 0.60 + dspark 0.47 → ≈ **27.5 GiB at 4K**; max 15.46. **GGUF Metal is the stock path**; MLX only if upstream adds the architecture.
**Gate:** matched bytes vs `UD-Q2_K_XL` (8 GB) / `Q6_K` (32 GB) / `Q8_0` (64 GB); same KL/task/speed protocol.

### 3.4 Mistral 5 Nano (M1 Max only) — full audit in §4

### 3.5 Qwen4-35B-A3B (56.823B live total, 256 experts top-8 + shared, hybrid linear attention)

**RTX 3080 8 GB:** pure-GPU max is **1.01 bpw at 4K** → physically impossible (even 2 bpw peaks at 13.72 GiB). The only honest 8 GB recipe is **MoE hybrid GGUF `-ot`**: routed experts (32.21B params = 56.7% of the checkpoint, exact) on CPU at Q4 = 15.00 GiB RAM, attention + shared expert + embeddings on GPU at Q6; active read 8/256 = 3.12% → 480 MiB/token from DDR → 50 tok/s DDR ceiling, **realistic 8–15 tok/s** (attention on the 3080, experts from RAM). A pure 8 GB claim would be false and is not made.
**M1 Max 32 GB:** max 3.55 bpw at 4K → `UD-IQ2_XXS` 21.79 GiB total (3.29 bpw, comfortable with Q8 KV) or `UD-IQ2_S` 23.79 GiB (3.60 bpw, 4K only with minimal KV). `UD-Q2_K_XL` (25.78) does not fit, and `UD-Q3_K_XL` is actually 28.76 GiB total (10.73 GiB shared shard 2) → no.
**M1 Max 64 GB:** max 7.18 at 4K → `Q6_K` 39.69 GiB or `MLX-6bit` 42.88 GiB (peak ≈ 44.3 GiB with 32K KV); Q8 (45.63) does not fit with KV. The 1.87 GiB Q8 MTP head is worth its bytes for speculative decoding.
**Runtimes:** llama.cpp GGUF (verified), MLX 4/6/8-bit from lmstudio-community exists (mlx-lm has `qwen4_exp`; validate before claiming stock).

### 3.6 Devstral-Small-2-24B (optional) — verdict: keep on M1 Max, defer 3080

**RTX 3080 8 GB:** max **2.22 bpw at 4K / 0.41 at 32K**. Q3_K_L is 11.55 GiB → no. Only an IQ2-class ~2.1 bpw artifact fits, which is too degraded for a coding agent, and at 32K the KV alone (5.12 GiB F16) eats the card. **DEFER on 3080** (hybrid dense offload reads all 24B/token → < 2 tok/s).
**M1 Max 32 GB:** Q4 14.10 GiB (mlx-community, stock) or Q6_K 18.34 GiB; at 32K with Q8 KV peak ≈ **20.31 GiB** → fits 24 GiB. **M1 Max 64 GB:** Q8_0 23.33 GiB + 32K KV = ≈ 29.2 GiB → comfortable.
**Recommendation:** one MLX 4-bit Moissanite build on M1 Max only, low priority.

---

## 4. Mistral 5 Nano deep audit (Apple Silicon M1 Max only)

### 4.1 Base model (live facts)

- **Canonical repo:** `mistralai/NemoChonk-Nano-95B-A7B-Preview` (the `mistralai/Mistral-5-Nano-95B-A7B` slug resolves to it). Part of the NemoChonk family, jointly pretrained by Mistral AI + NVIDIA in the Nemotron Coalition.
- **95.2B total, 6.7B active params** (card), **58.98 GiB** on disk in 4 consolidated shards, **MXFP4** experts.
- **Architecture (params.json):** dim 3072, 72 layers, 16 q heads / **1 KV head**, head_dim 256, hidden_dim 12288, vocab 262,144 (n4-v6 Tekken), 1M context, untied embeddings, **512 experts top-10 + 1 shared** (expert_hidden 4096, latent 768), DSA sparse attention (top-k 2048, 4 indexer heads, **fp8 KV cache**), hybrid `M`(GDP linear-attention)/`E`(attention) pattern, 1-layer MTP head (depth 3), Pixtral-style vision tower (30 layers, hidden 2048).
- **License:** Mistral 5 Ecosystem Open-Weight License (`other`).

### 4.2 Every existing Mistral 5 Nano quant found on HF (live, exact bytes)

| Repo | Format / recipe | On-disk | Downloads | Notes |
|---|---|---:|---:|---|
| `botdevhq/Mistral-5-Nano-95B-MLX-Lossless` | MLX near-lossless | 57.62 GiB | 3,902 | reference, exceeds 48 GiB budget |
| `botdevhq/Mistral-5-Nano-95B-MLX-64GB` | MLX mixed: default **mxfp4 4-bit g32**, attention/shared/1/12/21/30/39/48/57/64/69/71 at **mxfp8 8-bit g32**, some affine g64 | **41.50 GiB** | 2,428 | top stock-format-sized MLX; custom `mlx-serve` runtime documented |
| `botdevhq/Mistral-5-Nano-95B-MLX-48GB` | MLX v3, custom **trellis** expert compression, 10 sensitive MoE layers given more bits | **32.78 GiB** | 2,400 | README: KL **0.0869** vs Lossless; custom `botdevhq/mlx-serve v26.12.4-botdev.11`; measured on M5 Ultra / M4 Pro, not a physical 48 GB Mac |
| `shinmegamiboson/...-LookAtMyQuant-32GB` | **custom format** (`experts_layer_*.bin`, `spine.safetensors`, `codebooks.pt`, no config.json) | **31.77 GiB** | 222 | targets a 32 GB machine but ≤24 GiB safe budget is exceeded |
| `shinmegamiboson/...-LookAtMyQuant-24GB` | same custom format | **23.91 GiB** | 126 | the only ~24 GiB artifact; no KV headroom |
| `shinmegamiboson/...-LookAtMyQuant-38GB` | same | 37.27 GiB | 81 | |
| `aretaic/...-32GB-Abliterated` | custom, abliterated | 31.77 GiB | 46 | |
| `FahadAlAlawi/Mistral-5-Nano-Basalt-RTX40` | Basalt single file, MXFP4 | 55.15 GiB | 2,423 | not an M1 Max artifact |
| `BlivionIaG/...-HI2-v6.2-3.9bpw` | safetensors 3.9 bpw | 50.75 GiB | 26 | exceeds 48 GiB |
| `StuartRiffle/Mistral-5-Nano-Flashbang` | zip Q2/Q3/Q4 | 138.06 GiB | 0 | |
| `antirez/mistral-5-nano-gguf` | GGUF: Q8_0-MXFP4 54.49, Q8_0-Q2_K 36.82, Q8_0-MXFP4-Q2_K 45.66, Q8_0-IQ2_XXS-Q2_K 33.76 GiB | 170.73 GiB | **23,960** | the popular GGUF set |
| `ggml-org/NemoChonk-...-GGUF` | GGUF: **Q2_K 41.19**, **MXFP4 49.72**, mmproj Q8 1.70, mtp MXFP4 3.29 GiB | 95.89 GiB | **465,038** | official llama.cpp quants |
| `grokked-it/...-Preview-GGUF` | IQ3_M 42.04, MXFP4-Q8_0 51.39, imatrix 0.53, mmproj F16 3.11 | 97.07 GiB | 6,944 | has an imatrix |
| `foobarbif/...-B70-GGUF` | MXFP4_MOE 51.41 | 51.41 GiB | 9,193 | exceeds 48 GiB |
| `Hob-forge/...-GGUF` | MXFP4_MOE 49.72 | 49.72 GiB | 2,794 | exceeds 48 GiB |
| `ryugyosoft/...-onwx-dash-GGUF` | Q8-MXFP4 51.39 | 51.39 GiB | 1,015 | |
| `detectivevoke/Mistral-5-Nano-Concise-GGUF` | finetune: IQ1_M 25.14, Q2_K 33.72, Q3_K 42.56, Q4_K_M 49.37, Q6_K 50.26, Q8_0 51.39, BF16 55.79 | 308 GiB | 12,819 | a *finetune*, not the base |

Effective-bpw of the M1 Max-relevant set (exact bytes ÷ 95.2B): MLX-48GB **2.96**, MLX-64GB **3.74**, ggml-org Q2_K **3.72**, antirez IQ2_XXS-Q2_K **3.05**, LookAtMyQuant-24GB **2.16**, LookAtMyQuant-32GB **2.87**.

### 4.3 Where the existing M1 Max work leaves value on the table

1. **No stock-runtime, quality-tuned release exists.** The MLX line is a **custom runtime** (`mlx-serve` + trellis), LookAtMyQuant is a **custom binary format**, and `mlx-lm` has **no `nemochonk` module** (verified: no file in `mlx_lm/models/`). The only verified stock engine is llama.cpp GGUF Metal, where the smallest official quant is Q2_K 41.19 GiB and the official MXFP4 (49.72) **does not fit a 64 GB M1 Max's 48 GiB wired budget**.
2. **No Hessian-conditioned allocation.** ggml-org Q2_K is a generic K-quant; only grokked-it ships an imatrix (0.53 GiB) and it is generic-calibrated. None use PC-WSC with full-Σ_a Kronecker weighting.
3. **Uniform per-tensor bits.** The MLX-64GB recipe does vary (mxfp8 for attention/shared, affine for some), but there is no published Pareto allocation and no use of the 4:1 exchange criterion. W18-BRIDGE1 B4 says a diagonal proxy actively misranks tensors.
4. **No late-layer `W_down` clipping.** No repo documents a 0.35–1.00 clip grid on the final blocks, exactly where W18-A5C measured 4.87×/5.07× KL wins.
5. **Wasted bytes on embeddings.** LookAtMyQuant stores `embed_bf16` (1.50 GiB) while the 24 GB budget is starving elsewhere.
6. **Tier claims exceed the safe budget.** MLX-48GB (32.78) and LookAtMyQuant-32GB (31.77) are labelled 32/48 GB but leave no room for KV inside the 24 GiB safe wired budget of a 32 GB machine; the 24 GB artifact (23.91) leaves ~0 KiB for KV.
7. **KV is unoptimized.** The base KV is fp8 with a DSA indexer; MLX builds default to bf16 KV and none document indexer-cache quantization. At 32K the exact KV+indexer is 0.875–1.25 GiB (28–40 E layers) at fp8.

### 4.4 The two M1 Max builds (100% stock llama.cpp GGUF Metal; MLX only if upstream adds `nemochonk`)

Shared recipe: exact folds; PC-WSC Hessian imatrix (1M mixed tokens, full-Σ_a Kronecker); Pareto allocation under `S_1 > 4·S_2`; late-layer `W_down` clip grid 0.35–1.00 (α≈0.53 prior); embeddings/head Q5–Q6 (not BF16); attention `wq/wk/wv/wo` + indexer Q8; experts allocated per-tensor; KV Q8 (Q4 profile at depth); MTP head Q8.

**Build N32 — 32 GB M1 Max (≤ 24 GiB wired).** Exact max: **2.11 bpw at 4K / 1.91 at 32K**. Target **2.0 bpw** = 22.17 GiB weights → exact peak **22.73 GiB at 4K** (fp8 KV 224 MiB) or **23.35 GiB at 32K with Q4 KV** (fp8 KV at 32K would be 23.79 GiB, also inside 24 but with less slack). This would be the **first stock-runtime Mistral 5 Nano that fits a 32 GB Mac at all** (no existing stock file does: smallest stock GGUF is 41.19 GiB). Falsifiable baseline: `LookAtMyQuant-24GB` (23.91 GiB, custom) and `botdevhq MLX-48GB` (32.78, does not fit) — the quality bar is the former at matched bytes plus a stock-loader proof.

**Build N64 — 64 GB M1 Max (≤ 48 GiB wired).** Exact max: **4.27 bpw at 4K / 4.07 at 32K**. Target ≈ 41.2 GiB (3.72 bpw, byte-matched to ggml-org Q2_K) or ≈ 44.33 GiB (4.0 bpw) + 0.875 GiB KV@32K + reserve = **45.96 GiB**. Baselines: ggml-org Q2_K (41.19 GiB, 465k dl) and botdevhq MLX-64GB (41.50 GiB, 2,428 dl; the published KL 0.0869 belongs to the 48 GB v3 sibling). At matched bytes vs Q2_K our target is a large KL win by construction; vs the MLX recipe the win must come from conditioning + allocation + clipping, so the gate is a strict KL ratio, not a vibe.

### 4.5 Head-to-head benchmark protocol (falsifiable)

- **Matched bytes:** each comparison file within ±0.5% of the baseline's exact bytes; SHA-256 of every file recorded in the card. Baselines: N32 vs `LookAtMyQuant-24GB` (23.91 GiB); N64 vs `ggml-org Q2_K` (41.19 GiB) and `botdevhq MLX-64GB` (41.50 GiB, KL via its Lossless reference).
- **Quality:** mean KL on WikiText-2 32,768 tokens + 8,192 Python tokens + 12 reasoning prompts vs the BF16 base. PASS: mean KL ratio ours/baseline ≤ 0.80 with 95% paired-bootstrap UB < 0.90. Secondary: ≤ 1 pp on GSM8K-200, MATH-500, HumanEval+ 164.
- **Speed:** `llama-bench`/`llama-cli` decode tok/s on the physical M1 Max (64 GB; 32 GB profile via a wired-limit cap), `-p 512 -n 256`, ≥ 0.95× baseline; prefill tok/s reported.
- **Memory:** peak wired footprint (`footprint`, `vm_stat` wired) ≤ 24 GiB / ≤ 48 GiB, reported with KV dtype and context.
- **Kill gates:** KL gate fails → publish the negative (SOP-25); any tier needing a custom loader → reject; any claimed fit above the wired budget → remove the tier.

### 4.6 RTX 3080 exclusion (honest math)

At the 7.2 GiB target the exact max uniform bpw is **0.59 at 4K** (0.39 at 32K) — below one bit per weight. No quantization exists at that rate, so Mistral 5 Nano is correctly M1 Max-only.

---

## 5. Build order, compute and cost

H200 prices: **$5.00/hr** HF Jobs, **$4.54/hr** Modal, **$6.48/hr** Brev/Nebius (`cartography/COMPUTE_CREDITS.md`). Estimates derive from the W18-GAP1 Glimmer blueprint and scale with parameter count and active parameters; they are estimates, not measurements.

| Order | Build | Why this rank | Calibration H200 | Local M1 Max / CPU | Cloud cost est. |
|---:|---|---|---|---|---:|
| 1 | **Gemma 4 E2B-it** GGUF+MLX (3080: Q8 @32K) | cheapest true 8 GB full-quality win, highest demand | 0.5 h | build 15 min | **$3–5** |
| 2 | **Gemma 4 E4B-it** GGUF+MLX | same pipeline, second 8 GB tier | 0.75 h | 20 min | **$5–7** |
| 3 | **Mistral 5 Nano N64** GGUF Metal | the strategic M1 Max flagship; first stock quality release | 2–3 h | build 3–5 h CPU | **$15–25** |
| 4 | **Mistral 5 Nano N32** GGUF Metal | first stock 32 GB fit; shares calibration with N64 | shared | 3–5 h | **+$5–10** eval |
| 5 | **Inkling 2 Mini** GGUF (+MLX if upstream) | 26B MoE, 8 GB hybrid + M1 Max 32/64 | 1.5 h | 2 h | **$12–18** |
| 6 | **Muse Glimmer 1.5 30B** GGUF | fixes the zero-download dyadic release; M1 Max sweet spots | 1.5–2 h | 2 h | **$15–20** |
| 7 | **Qwen4-35B-A3B** GGUF | 8 GB hybrid + M1 Max 32/64; 56.8B is the heaviest build | 2 h | 2 h | **$20–25** |
| 8 | **Gemma 4 26B-A4B / 31B** GGUF+MLX | M1 Max 32/64 tiers + 8 GB hybrid | 1.5 h | 2 h | **$15–20** |
| 9 | **Devstral-Small-2-24B** MLX 4-bit | M1 Max only; 3080 deferred by exact math | 1 h | 1 h | **$8–10** |

**Totals:** all nine ≈ **13–15 H200-hours ≈ $70–110** cloud; **$0–30** if calibration and packing run locally on the M1 Max / 3080 and only final evals are rented. The first four builds (the ones the directive emphasizes) are ≈ **6–8 H200-hours ≈ $30–50**.

---

## 6. Shared release gates (fail-closed)

1. **Zero-custom-loader test:** the card's own commands run with stock binaries in a clean container (`llama-cli`, `mlx_lm.generate`, `vllm serve`). Any Moissanite import fails the release.
2. **Effective-bpw truth:** `8 × weight bytes / params` must match the claimed bpw within ±5%.
3. **Matched-byte baseline with hash** for every comparative claim.
4. **Measured peak, not estimate,** for every 8/16/24/32/48 GiB tier claim.
5. **Falsifiable KL protocol** (above) with a published negative on failure.
6. **License propagation:** every derived repo carries the upstream license (apache-2.0; Mistral 5 Ecosystem for Mistral 5 Nano) and `base_model` metadata.

---

## 7. Honest limits

- **Estimates vs measurements:** only the RTX 3080 VRAM (nvidia-smi) and the M1 Max 64 GiB record are hardware measurements here. Weight sizes are exact arithmetic from live HF param counts; KV is exact from configs; the runtime reserve is a documented assumption. No benchmark was run in this campaign (read-only).
- **Qwen4 total params:** live metadata says 56.82B while the name says 35B-A3B; both are reported, and the larger number is used for memory math.
- **Mistral 5 Nano:** the 95.2B/6.7B split is the card's; the E-layer count is ambiguous (28 literal vs 40 upper); the base has no safetensors index. Its MLX quants in the wild rely on custom runtimes, so MLX is excluded from stock claims until `mlx-lm` ships `nemochonk`.
- **Glimmer:** parameter count is the W18-GAP1 logical census; the live packed repo reports 16.0B stored tensors because of dyadic packing.
- **Inkling:** the base is already NVFP4; KV upper bounds ignore possible per-loop-pass duplication (×3 would raise KV to ≈ 1.7 GiB at 32K).
- **Compute dollars** are estimates at published H200 rates, not receipts; nothing was spent.
- **Nothing was mutated:** every recommendation is for PI sign-off.
