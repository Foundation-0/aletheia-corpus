# WAVE-34 Portal Excavation — Track A: Inkling-2-Mini LookAtMyQuant + GMoE + TRMP + Flagship Scaling Feasibility

- **Date (UTC):** 2026-12-01 · **Agent:** single-agent scout (0 subagents, 0 Claude) · **Mode:** public-only, metadata/config/paper/API + exact integer/Fraction byte math; **zero model weights downloaded or loaded** (0 torch loads, 0 GPU weight residency).
- **Machine (live-verified):** NVIDIA GeForce RTX 3080 Laptop GPU, 8192 MiB VRAM (`nvidia-smi`), 31 GiB host RAM (`free`: 14 GiB MemAvailable at scan time), 699 GiB free on `/` (`df`), i9-11900H (S183 dossier: AVX-512, 356.68 GB/s STREAM Triad).
- **Deliverables:** this report · `WAVE34_INKLING_DAG.json` (28 nodes / 28 edges, acyclic, depth ≤ 2) · `WAVE34_INKLING_INTERPOSE.json` (SOP-19 tool output) · `WAVE34_PREREG_DRAFT.md` (`EXP-Q121`) · helper scripts `w34_feasibility.py` (3× `-I` determinism PASS), `w34_build_dag.py` + raw fetch evidence `w34_*` in `scratch/`.

## 0. Executive Summary

1. **All 4 assigned portals exist, are public, and were excavated in full** (full model card + 90-file byte-exact tree + config + split manifest; all 22 repo files; full arXiv HTML; full PDF text). One version nuance: `arxiv.org/pdf/2610.18649` resolves to **v2** (26 Nov 2026), not v1; both versions are listed on the abs page.
2. **PI insight verdict: CONFIRMED, with a sharp correction.** We already run Inkling-2-Mini (26.4B MoE) on this exact machine (`ahrazzle/Silqing-2.0`, 12.07 GB `.slqi`, 6.122 GiB static VRAM @ T=32768, 36.47 tok/s B=1 K=3) and ship `SiliGemma-3.0` (Gemma-4-E4B, 8B total). But our **Qwen** flagship is still Qwen2.5-1.5B (`SiliQwen-3.0`, 4.7304 bpw). Exact byte math shows we can ship **Qwen3.5-9B / Gemma-4-12B fully VRAM-resident at up to 4.0 bpw**, **Qwen3-14B at ≤3.5 bpw**, **Gemma-4-26B-A4B (25.8B MoE) fully VRAM-resident at 2.0 bpw**, and **Qwen3.8-27B / Gemma-4-31B via 1.5 bpw pure-VRAM or hot/cold hybrid at 2–3 bpw** — all inside the 7.2 GiB usable VRAM + 19 GiB host budget. Every candidate repo ID, param count, license (all **apache-2.0**) and gating (**all gated=false**) was verified live.
3. **LookAtMyQuant (LAMQ)** is a sensitivity-measured knapsack **quantization compiler** (trellis/NVFP4 codes, per-row Fisher allocation, proximal distillation). Its headline results: Inkling-2-Mini 3.9+5.6 GB flash split retains **96.5% of BF16 macro-4** (78.78% vs 81.66%); **Qwen3.8-27B in 7.2 GB @ 2.1 bpw matches the original's 401/540 exact-answer math** and beats Unsloth UD-IQ2_XXS (348/540). **We already attempted a LAMQ→SiliQuant transfer in Track S240** (Silqing-2.1 @ 2.5487 bpw): 30.8% smaller than Silqing-2.0 but **quality kill-gates FAILED** (WT2 PPL 9.567 vs 7.752; ARC 79.69% vs 82.81%). Novelty for "LAMQ-style allocation" is therefore **N0 internally**; the open gap is *task-targeted* (Kintsugi-style) repair, not average-KL allocation.
4. **GMoE (2611.36205v1, Meituan LongCat)** adds hidden-space grouping as an orthogonal MoE scaling axis with exact training-alignment operators (√G forward scaling, γ/√G load-balance recalibration) and a **1.79× sparsity-scaling law**; 69B-A3.8B beats fine-grained baseline 13/13 benchmarks @5T tokens. Direct relevance: our MoE flagships' hot/cold expert placement and any future grouped-expert architecture work; **no code/HF release found in the paper** (only DeepGEMM link).
5. **TRMP (2610.18649v2, Relational Intelligence)** ports TRM training machinery (deep supervision, truncated recursion, ACT smooth-min halting, deduction lattice) to typed message passing: **16k–65k params** solve Sudoku-Extreme 99.4–100%, N-Queens 10×10→16×16 zero-shot 63%, SAT beats QuerySAT at 1/5 params. Direct relevance: our looped-model line (S96/S199/S206/S210, Inkling loop core) — **truncation cost grows with graph diameter; factor graphs transfer size, peer graphs survive truncation**. Code public: `rel-int/TRMP` (generic code in `discopy.neural`).
6. **Direct competitor alert:** `professorpalmer/Kintsugi-Inkling-2-Mini` (Apache-2.0) ships Inkling-2-Mini at **2.444 bpw EXL3 trellis, 9.07 GB, KL 0.0310, 262K context on a 12 GB card** (q4_0 KV, 9 KiB/token), AppWorld statistically tied with official weights (595 vs 592, p=0.78). Requires ≥12 GB VRAM — **our 8 GiB card is below their floor**, but our Silqing-2.0 already occupies the 8 GiB niche with SECDED ECC + quantized KV that Kintsugi lacks.

---

## 1. Portal 1 — `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB`

**URL:** https://huggingface.co/shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB
**API verification:** `private=false`, `gated=false`, `disabled=false`, sha **`5e4fec653bd6de51ff10bb5e1e11b4bdbe09fb45`**, lastModified 2026-11-30T22:31:37Z, 4,393 downloads / 25 likes. Tags: `trellis, inkling2_loop, lookatmyquant, quantization, moe, flash-offload, mlx, modelopt`. `quantization_config: {quant_method: modelopt, quant_algo: NVFP4}`.

### 1.1 Base lineage (exact, from upstream config + S183 dossier cross-check)

Base: **`thinkingmachines/Inkling-2-Mini`** (https://huggingface.co/thinkingmachines/Inkling-2-Mini, `private=false`, `gated=false`, Apache-2.0, sha `fcd43a4241eb71e9f56f5f4d4bb125438cc613d9`, released 2026-11-20, 264,829 downloads / 7,044 likes).

| Field | Value (config.json verified) |
|---|---|
| Architecture | `Inkling2LoopForConditionalGeneration` (`inkling2_loop`) |
| Total params | **26.4B** (26,386,412,544 HF-unpadded per S183; safetensors element total 26,388,646,440 incl. padding) |
| Active params | **3.4B unique / 5.4B effective** (3-pass loop; S183 exact: 5,347,372,032 text w/ vocab) |
| hidden_size | 2304 |
| Physical layers | 24; loop core `[6,18)` × **3 passes** (`gate_rank=64`, `is_varloop=false`) → 48 logical visits |
| Attention | 24 heads, **8 KV heads**, head_dim 128; 20 SWA layers (window 1024) + 4 full (`{5,11,17,23}`); learned relative bias (`d_rel=16`, `rel_extent=1024`), short conv k=4, no RoPE |
| MoE | **128 routed experts/layer, top-8**, 0 shared, expert intermediate 1152, sigmoid scoring + bias, `route_scale=8.0`, softcapped SwiGLU (gate 4.0 / up 25.0) |
| Vocab | 201,024 padded / **200,058 unpadded**; untied embed/unembed |
| Context | 1,048,576 (1M) native |
| Extras | vision tower (23 ViT layers, 318,256,128 params, excluded from this build); MTP/DSpark draft head (`mtp.safetensors`, 317,897,872 params) |
| Native checkpoint | 20.16 GB mixed **NVFP4 (experts L0–19) + MXFP8 (experts L20–23) + BF16** attention/controllers; BF16 dequant = 52.77 GB |

### 1.2 Exact file inventory (90 files, **9,464,361,624 B = 9.464 GB** total; tree API verified)

| Component | Files | Exact bytes |
|---|---|---:|
| Cold experts (disk-streamed) | `layer_00..23_cold.bin` (24) | **5,372,338,176** |
| Hot packed layers (resident) | `layer_00..23_packed.safetensors` (24) | **3,224,926,464** |
| Input embeddings (mmap) | `embed_int8.bin` (200,058×2,304 sym-int8 + fp16 row scales) | 461,333,748 |
| L18 flash memory (mmap) | `l18_memory_flash.bin` (136.3 MB 1M-slot PKM `1024×1024×256` int4+fp16 + 92.9 MB 2,440-leaf rank-16 Empirical-Bayes oblique KL-tree) | 229,234,960 |
| Head | `head_packed.safetensors` | 196,692,652 |
| Steering + 24 trained fp32 routers | `steering.safetensors` | 121,820,328 |
| Dual effort=0 routers (fp16 + fp32 bias) | `routers_effort0.safetensors` | 14,173,112 |
| L18 RAM projections/trees | `l18_memory_ram.safetensors` | 13,849,918 |
| Codebooks | `luts.safetensors` | 34,328 |
| Split manifest | `split.json` (`inkling2-split-v2`) | 400,072 |
| Tokenizer | `tokenizer.json` | 26,178,678 |
| Layer meta (25) + configs + README + chat template | misc | ~100 KB |

Memory split (card claims, cross-checked against file sizes): **3.88 GB resident** (3.347 GB hot experts+attn+head+steering+routers + 0.52 GB working: 256 MB LRU + 16K KV + staging) + **5.60 GB cold flash** (5.372 cold + 0.229 L18). 1,059 hot / 2,013 cold experts of 3,072, ranked by high-effort **calls-per-byte** on 1,249 full-length traces.

### 1.3 Quantization recipe (exact claims from card)

1. Base `v5_8p9GB`: non-uniform **trellis/NVFP4** quantization — **2.60 bpw experts, 5.32 bpw attention**; embeddings sym per-row int8+fp16 (rel L2 err 0.00853).
2. Hot/cold split by calls-per-byte; 16 KB page-aligned cold records.
3. **Stage-2 flash-aware router distillation** (Arm 2a): straight-through, teacher-KL vs untouched BF16 on on-policy traces + **differentiable cold-byte penalty** → cold reads 100.7 → **33.8 MB/token** (96.83% RAM+LRU hit).
4. **Stage-2 L18 hybrid flash memory** (Arm 2c): QuantSilentPKM (phase-gated inside thinking, causal prompt-anchored, hard-silence ReLU margin 0.15) + EmpiricalBayesKLTree (2 oblique trees, min_samples 180, rank-16 LoRA, EB shrinkage τ=250, margin 0.12) → **+6.25 pp** dev macro-4 over Arm 2a at 0.00 perplexity drift.
5. Dual mode-switched routers: `effort=0` prompts swap in unmodified routers (+0 MB RAM), restoring MMLU-Pro +10.00 pp (McNemar p=0.00054).

### 1.4 Benchmarks (card-verified; 762-item high-effort suite, greedy, exact mmap readback 0.0 diff)

| Build | Disk | RAM | Macro-4 | vs BF16 | MMLU-Pro/GPQA/MATH-500/HumanEval | 16K recall | Cold MB/tok |
|---|---:|---:|---:|---:|---|---:|---:|
| BF16 reference | 52.80 GB | 52.80 GB | **81.66%** | 100% | 81.50/70.71/77.50/96.95 | 100% | 0 |
| Stage-1 split (unmod routers) | 9.19 GB | 3.89 GB | 79.16% | 96.9% | 79.00/64.14/79.00/94.51 | 100% | 100.7 |
| **This build (Arm 2c)** | **9.46 GB** | **3.88 GB** | **78.78%** | **96.5%** | 78.00/66.16/79.50/91.46 | **100% (16/16)** | **33.8** |
| All-in-RAM 3.9 GB | 3.85 GB | 3.85 GB | 46.68% | 57.2% | 40.00/31.82/51.50/63.41 | — | 0 |

iPhone Air (A19 Pro, 5.99 GB app limit): **8.5–11.0 tok/s** decode, 1.59–3.56 s TTFT, 3.84 GB peak; 304/304 token-exact parity vs macOS MLX. Build cost ~1.66 B200-hours. Limitations (card): effort=0 speed-vs-recall trade; prefill touches more cold experts; **text-only (vision tower excluded)**.

### 1.5 Symmetric portfolio (SOP-18) — all public, API-enumerated

**HF `shinmegamiboson`: 17 models, 0 datasets, 0 spaces.** Inkling-2-Mini LAMQ **3.9 / 4.7 / 5.4 / 8.9 / 11.2 / 12.8 GB** + **3.9-5.6 split** + drafter (179 MB 4-bit DSpark); `Sovereign-Inkling-2-Mini-12.8GB`; **`Qwen3.8-27B-LookAtMyQuant-7.2GB`** (2.1 bpw; 401/540 math = original; HumanEval 73.8 vs UD-IQ2_XXS 67.1; MMLU 78.8 vs 75.0; GSM8K 94.5 vs 92.7); **`Qwen3.5-4B-LookAtMyQuant-1.2GB`** (+drafter); `Bartleby-Qwen3.5-9B`; `Sentinel-{0.8B,2B,4B,9B}-LookAtMyQuant` (deception/backdoor monitors).
**GitHub `ShinMegamiBoson`: 5 public repos** — `lookatmyquant` (767★, MIT, main `2021877957890c2e7059b8a524a8b3b3d74d0821`), `OpenPlanter` (2,861★), `epistemicevolution` (SpecEval/SpecEvolve — **already referenced by our queue EXP-Q109d**), `claude-learns-to-paint`, `splat-lod`.

---

## 2. Portal 2 — `drost-ai/finetune-inkling-2-mini`

**URL:** https://github.com/drost-ai/finetune-inkling-2-mini · **`gh api` verified `private=false`** · MIT · main **`9431d4af4dddf3ad97ebe44ac0f7484e0762055c`** · created 2026-11-30T19:24:40Z · 39★ / 2 forks.
**SOP-9:** branches = **`main` only**; PRs (state=all) = **0**. All 22 files fetched and read (README, SKILL, 8 references, 10 scripts, requirements, .env.example).

### 2.1 What it is

An **Agent Skill** (agentskills.io) + standalone scripts for **LoRA SFT of Inkling-2-Mini on Tinker cloud**, then optional local lossless merge → NVFP4 GGUF → llama.cpp/vLLM/SGLang serving. Reference run: **`migtissera/Tess-4.5-26B-A3B`** (1,073 coding trajectories + 132 self-distilled chat rows, 46.9M tokens, **$35.17** total training spend).

### 2.2 Core mechanics (the transferable part)

- **Adapter shape decision FIRST:** released checkpoint experts are already **NVFP4 (L0–19) / MXFP8 (L20–23)** — a LoRA delta on 4-bit weights rounds back toward zero (requantization loss). So `--adapter release` = **r32, α=32, train_attn=True, train_mlp=False, train_unembed=True** → adapters only on the **145 BF16 tensors** (6 attention projections × 24 layers = 144 + unembed). **~26.1M trainable, 99.5 MB adapter, 290 tensors.** Loop controllers (144), routers, norms, convs, embeddings, vision, MTP untouched byte-for-byte. `--adapter full` (r8, +experts, ~1.3B trainable, 5.2 GB) is **Tinker-only, unmergeable**.
- **Merge:** exact `bf16(fp32(W) + (α/r)·B@A)` on the 145 tensors; **~5.5 s laptop CPU, ~42 GB disk, ~32 GB RAM**; zero byte-size mismatches; copies 1,099 remaining tensors verbatim.
- **SDK traps handled:** patch **both** sync+async `create_lora_training_client` (tinker≥0.40.1 calls async); `adapter_config.json` lies `"all-linear"` — verify tensor keys; **silent tokenizer fallback** o200k→h200k in cookbook 0.6.0 (pin tinker≥0.40.1, cookbook≥0.7.1, tml-renderers≥0.5.0, assert H200k+tml_v0).
- **Training hyperparams:** lr 1e-4 linear decay, Adam (0.9, 0.95, 1e-8), batch 8 rows (~350K tok/step), 1 epoch = 135 steps, effort 0.9, 65,536-token H200k cap, group-aware session split (hash `seed:group`), SHA-256 dataset provenance, offline smoke test before any spend.
- **Data rules:** tools declared on every row (omission dropped bench 128→100/150); real thinking traces carry loss on every assistant turn; randomize paths per session (constant-path confabulation); ~10% self-distilled conversational slice (else model calls Bash on "Hey there!").
- **Export/serve:** llama.cpp **PR #33062** `--outtype auto` NVFP4→NVFP4 passthrough → **17.6 GB GGUF** (744 tensors: 40 NVFP4 + 186 Q8_0 + 518 F32) + 642 MB mmproj + 749 MB DSpark; `PYTHONPATH="$LLAMA_CPP/gguf-py"` trap; **RTX 4090 24 GB FlashAttention VMM OOM @27K** fixed by `--fit off -ctk q8_0 -ctv q8_0` flat 23.3 GiB @256K (74–92 tok/s; 158 tok/s @200K w/ DSpark q4_0 KV).

### 2.3 Results (README-verified)

| Eval | Base | Tess-4.5-26B-A3B | Δ |
|---|---:|---:|---|
| SWE-Bench Pro v2 Hard (51, xhigh) | 77.9% | **82.4% (42/51)** | +4.5 pp |
| LongBench v2 (503, ≤1M ctx) | 66.9% | 67.2% | +0.3 pp (64K SFT → 1M serve) |
| Held-out NLL (57 sessions) | 0.7920 | **0.7378** | −0.0542 |
| Greeting restraint (n=12) | 8/12 | 11/12 | 0 think leaks |

r32-release **matched** r8-full on validation NLL while staying mergeable. Prices (Nov 2026): train $0.75/M; sample $0.15/$0.015-cached/$0.50 per M; native 1M Tinker context, 98–99% prompt-cache hit.

### 2.4 Symmetric portfolio (SOP-10/18)

**GitHub `drost-ai` (User, 9 public repos, all `private=false`):** `tinker-ai-skill` (339★), `drost-community` (161★), `finetune-inkling-2-mini` (39★), `finetune-inkling-2-small` (22★, 594B-A17B recipe), `tess-core` (16★), `apksaw` (8★), `tess-memory` (5★), `drost-benchmarks` (4★), `tess-core-samples` (0★). **HF `drost-ai`: 0 assets.** Reference author **`migtissera`** HF portfolio (public): Tess-4.5-27B-GGUF (1.74M dl), **Tess-4.5-26B-A3B** (84♥) + GGUF, **Tess-4.5-594B-A17B**, Tess-4-35B-A3B, Tess-4-27B-NVFP4, etc.

**Hardware requirement summary:** training = Tinker cloud (0 local GPU); merge = laptop CPU + 32 GB RAM + 42 GB disk; local serve = Mac Metal 32 GB+ or **24 GB CUDA GPU** (their cuda24 profile). **Nothing in this repo trains on an 8 GiB GPU** — the 8 GiB-relevant transfer is the *mechanics* (frozen-quantized-experts + BF16-attention-only LoRA + exact merge), not the hardware recipe.

---

## 3. Portal 3 — arXiv 2611.36205v1: "Grouped Mixture-of-Experts"

**URL:** https://arxiv.org/html/2611.36205v1 (HTTP 200, 583,074 B HTML → 85,425 chars text). **arXiv:2611.36205v1 [cs.LG] 26 Nov 2026.** Authors: Chao Wang*, Tao Zhou*, Jiaqi Zhang (corr.), Han Lu, Yuwei Jiang, Mingliang Zhang, Hong Liu, Chang Lu, Weilin Cai, Gang Liu, Bole Zhou, Tao Li, Ge Li, Yipeng Mei, Yifan Lu, Xue Wang, Peng Pei, Yuchen Xie, Xunliang Cai — **Meituan LongCat Team**. License: arXiv perpetual non-exclusive. **No code/HF link in paper** (only https://github.com/deepseek-ai/DeepGEMM, MIT, 9,252★, verified public).

### 3.1 Exact operators

- Standard fine-grained MoE: `MoE(x) = Σᵢ gᵢ FFNᵢ(x)`, `S(x)=TopK(R(x)+b, k')`, aux loss `L_aux = γN Σᵢ fᵢPᵢ`.
- **GMoE layer:** `z = RMSNorm(W_proj x)`, split into G chunks `d_sub = d/G`; **forward scaling `z̃_g = √G·z_g`**; per-group softmax router `R_g` + aux-free bias `b_{g,i}`, top-k'; `y_g = Σ g_{g,i} FFN_{g,i}(z̃_g)`; **`GMoE(x) = W_merge[y_1;…;y_G] + Σ shared FFN(x)`**. Total experts GN', activated Gk' — routed FLOPs matched to ungrouped.
- **Training-aligned parameterization** (μP (a,b,c) framework): forward `G^a`, init `G^b`, lr `G^c`; initial pre-activation RMS ratio `G^{a+b−1/2}`; Adam update ratio `G^{a+c−α}`, α∈[1/2,1]. **GMoE chooses (1/2, 0, 0)** (√G forward scaling, baseline init & lr); merge init variance 1/d preserves output variance (`E[(W_merge y)²_k] = σ²_y`).
- **Load-balance calibration:** LM gradient to router attenuates `1/√G` (inner-product variance ∝ d_sub); aux gradient invariant ⇒ **`γ_GMoE = γ_base/√G`**. Aux-loss-free bias update rate reused unchanged.

### 3.2 Empirical claims (exact)

- Ablation (500M active / 10.5B total, G=8, 110B tokens): full 1.802/2.940 (train/val) vs w/o √G 1.827/2.972, w/o all 1.834/2.978. Router-logit RMS without √G = 0.354 ≈ 1/√8. γ=3e-4 (calibrated from 1e-3) beats direct transfer.
- Parameter-matched controls: GMoE 1.794/2.930 beats fine-grained+projections 1.829/2.972 and wider-shared 1.819/2.957 ⇒ gains not from extra params. Shared merge projection hurts more than shared input projection.
- **Sparsity scaling law:** sweep N'∈{128…2048} (3.07→37.04B total, ~500M active, G=4, 250B tokens): `L_base(s)=3.152·s^−0.017`, `L_GMoE(s)=3.121·s^−0.017` ⇒ **s_base/s_GMoE = (3.152/3.121)^{1/0.017} ≈ 1.79**.
- **GMoE-69B** (G=4, 3.8B active; **N-gram embedding 31.4B = 46% of params**; LongCat-Flash-Lite backbone, MLA, 14 shortcut layers, 256 FFN + 128 zero-experts, 12 selected; 5.0T tokens, seq 8192): **beats fine-grained-69B on all 13 benchmarks** (MMLU 74.36 vs 70.90; GSM8K 72.90 vs 67.44; GPQA-D 35.96 vs 30.34; HumanEval+ 59.76 vs 55.49; …). Beats **LatentMoE-69B on 10/13 @1.4T** (loses BBH, MGSM, MATH).
- Mechanism: cross-group linear CKA **0.816 inputs → 0.365 routing → 0.092 outputs** (overlapping views, differentiated routing, complementary updates). Matched-granularity control (512 experts, 24 active both) still favors GMoE ⇒ not just finer granularity.
- G sweep: optimal G grows with width d; FP8 utilization falls with G ⇒ **G=4 chosen at d=3072**.

### 3.3 Systems (exact)

EP=G group-local placement: module fwd+bwd **37.327→30.232 ms (−19.0%)**, NVLink **928.273→144.021 MiB/GPU (−84.5%)** (cost: 2× expert params/rank). Fused FP8 kernels + static buffers + CUDA Graphs: **29.782→7.243 ms (4.11×)**. End-to-end 69B: 8-GPU step **76.296→42.716 s (1.79×)**, 196.38k tok/s; 16 GPU 383.23k; 64 GPU 1,380.48k tok/s.

### 3.4 Limitations & relevance

Limitations (stated/implicit): extra W_proj/W_merge params & FLOPs; group-local EP trades memory for communication; gains diminish beyond moderate G; N-gram embedding dominates 69B param budget; no public weights/code. **Relevance to us:** (a) exact √G/γ-scaling operators are candidate transfers for any grouped-expert retrofit of our MoE flagships; (b) group-local placement is the distributed analogue of our **hot/cold expert residency** (S45/S183 HYST); (c) CKA routing-divergence methodology is a ready-made audit for our loop/steering tracks. **Novelty: N0** (published paper; our use would be transfer, not discovery).

---

## 4. Portal 4 — arXiv 2610.18649: "Tiny Recursive Message Passing"

**URL:** https://arxiv.org/pdf/2610.18649 → **resolves to v2** (header: `arXiv:2610.18649v2 [cs.LG] 26 Nov 2026`; abs page lists v1+v2). PDF 2,464,345 B → pdftotext 133,895 chars (temp PDF deleted after extraction). Authors: **Tommaso Salvatori, Matteo Forasassi, Alexis Toumi, Giovanni de Felice** — Relational Intelligence, Inc + TU Wien. Code: **https://github.com/rel-int/TRMP** (`private=false`, 18★, main `287244a220f9fdf998a05eaf476b2c6b32f93ae9`; no license file detected via API → treat as all-rights-reserved until clarified; generic code lives in `discopy.neural` / `rel-int/discopy-next`).

### 4.1 Exact operators

- Typed message passing: `(m^{t+1}_{v→w}, h^{t+1}_v) = f_τ((m^t_{w→v})_{w∈N(v)}, h^t_v, c_v)`; **pooling module** (invariant, GRU memory) and **Deep Sets module** (equivariant, memoryless); weights tied to vertex *types*, not vertices ⇒ size transfer.
- Three nested loops: inner R rounds (answer state a fixed) → outer cycle updates a via small GRU (`a^{k+1} = LayerNorm(GRU_a(h^{k+1}, a^k))`, <10% params) → K cycles per deep-supervision step (K×R).
- **Truncated recursion:** `s^{(K)} = G_θ^{K_g}( sg( G_θ^{K−K_g}(s^{(0)}) ) )`, `G_θ = U_θ ∘ Φ^R_θ` — forward dynamics unchanged, gradient window g = K_g·R rounds.
- **ACT halting:** per-vertex logit `q_v = w_q·sg(a_v)`, pooled by **smooth minimum `q = −log Σ_v exp(−q_v)`** (one unconvinced vertex blocks halting); BCE per vertex vs correctness; best-of-P noisy rollouts ranked by halting head.
- **Deduction lattice:** `L_{ℓ+1} = Π(p_θ(·|L_ℓ), L_ℓ)` — multi-hot candidate sets, monotone elimination (keep/commit/restart, DPLL-like with learned propagation); conflict ⇒ restart; lattice model **never outputs a wrong SAT assignment, only timeouts**.

### 4.2 Empirical claims (exact)

- **Sudoku-Extreme:** 32,784-param ACT **99.4% single pass, 100% best-of-64**; 16k factor-graph model trains **~10 min H100 / ~9 h 32-thread Xeon 8480C**; 50× fewer params than previous best (27M→55% original benchmark paper; 800k prior neural SOTA).
- **Maze-unique (30×30):** 60,720-param ACT **100% (1,000/1,000)**.
- **N-Queens zero-shot size transfer:** 15,985 params, train 10×10 → **99.0/95.6/80.9%** at 11/13/16 (README; paper best FG 12×12: 63% avg @16×16 single pass, near-perfect to 20×20 with verifier); RRN T=64 collapses to 2% @16×16.
- **SAT (65k params):** G4SATBench lattice **99.7/99.5 easy SR/3-SAT, 72.5/76.1 medium, 12.3/29.5 hard**; RandCSPBench **95.6 3-SAT / 72.9 4-SAT** — beats QuerySAT (92.38/66.57) at **~1/5 params**; ACT best-of-64 hard 3-SAT 44.8 vs NeuroSAT 11.34 (**~4×**); single rollout ≈ NeuroSAT (1.5× on hard zero-shot).
- **Structural finding:** truncation cost grows with propagation distance — **peer graph (2-section) robust to truncated gradients; factor graph transfers across sizes** (degree constant). Lattice port (Davis et al. 2026) increases truncation robustness.

### 4.3 Limitations & relevance

Stated: wiring trade-off (truncation-robustness vs size-transfer); lattice weaker than best-of-64 on hard SAT splits; N-Queens run-to-run instability (checkpoint selected on 10×10); future work = learned heuristics inside exact solvers. **Relevance:** direct blueprint for our looped-model training line (S96 beyond-LoRA Inkling loop, S199 loopedqwen, S206 euler-loop, S210 loopquant): deep supervision + detached recursion + smooth-min halting are **exactly the machinery our 3-pass Inkling core and SiliLoop K=2..3 experiments lack**; the factor/peer dichotomy mirrors our message-passing vs dense-residual choices in S162 MaleCNS. **Novelty: N0** (published; transfer candidates only).

---

## 5. Nested-Link Excavation (SOP-18) — DAG summary

Full machine-readable DAG: **`WAVE34_INKLING_DAG.json`** (28 nodes, 28 edges, DFS-verified acyclic, depth ≤ 2, every GitHub/HF node `isPrivate==false`-checked before logging; one honest negative: `turboderp/exllamav3` → **404**, flagged `public_verified=false`).

Highest-signal depth-2 findings:

| Target | Verified status | Key facts |
|---|---|---|
| **`professorpalmer/Kintsugi-Inkling-2-Mini`** | public, Apache-2.0, main `dea82d54132cca09e8258cc38027c98d4fa28c3a` | EXL3 trellis **2.444 bpw experts, 9.07 GB**; KL **0.0310** (27% < UD-Q2_K_XL same-size); AppWorld **595 vs 592** official (p=0.78); **262,144 ctx on 12 GB** via q4_0 KV **9 KiB/token** (8 global passes); RTX 4070 64.5 tok/s @4k, 29.75 @245k; 24/24 needles @64k/117k/245k; **min 12 GB VRAM** (RTX 3080 Ti 12 GB checked; our 8 GiB laptop below floor); model file `CaryPalmer/Kintsugi-Inkling-2-Mini` (public, sha `ccef38b0e2da7eb07f8c94943516f4a5e40f6b68`, GGUF sha256 `7d93d5e8…`); method paper DOI 10.5281/zenodo.24455575 ("repair damage where tasks break, not where averages look") |
| **lookatmyquant.com/compiler/** | fetched 120,155 B | Per-piece sensitivity (matrices, freq-bucketed embed rows, **per-layer KV**) → knapsack; codes = programs in tensor-network rewrite grammar; **9 published methods reproduced exactly**; Gemma-4-E2B: **12× lower KL than Q4_K_M at same size**, GSM8K 59% vs 50% (orig 61%); biggest win: **2.35B per-layer LUT 6.56→4.25 bits**; Qwen3.5-4B/SmolLM2-360M 6–81× lower KL at equal cost |
| **lookatmyquant.com/2/** | fetched 57,138 B | Qwen3.5-4B **1.23 GB @2.3 bpw**: trellis PTQ on own worked math solutions (digit tokens 10×, per-row Fisher) + **4,000-step proximal distillation re-quantizing each layer once from original** (5.4 GPU-h: 37 min H100 build + 2.7 h B200 finetune); math 330/540 vs Bonsai-2-Ternary 328 (**McNemar p=0.93, tied**), KL 0.45 vs 0.59 (11/13 sources); e-means codebooks, QEP α=0.5, 1–4 bits across 1,520 row groups |
| `ggml-org/Inkling-2-Mini-GGUF` | public, sha `0bdc580634ceac4c4d921f452777bf44228de9af` | official IQ4_NL 17.63 GB; 980,857 downloads |
| `thinking-machines-lab/tinker-cookbook` | public, Apache-2.0, 4,391★ | ≥0.7.1 registers Inkling-2-Mini H200k tokenizer |
| `sgl-project/SpecForge` | public, MIT, 1,302★ | LAMQ DSpine drafter training |
| arXiv 2601.18089 **LatentMoE** / 2602.04870 **MH-LatentMoE** | abs fetched | GMoE's comparators (shared latent d/ρ single-router; multi-head latent + Head Parallel) |
| `rel-int` org | 7 public repos | TRMP, discopy-next, CircularEP (14★), optyx, marimo, Category_Theory_Machine_Learning, rel-int.github.io |
| `turboderp/exllamav3` | **404 NOT FOUND** | Kintsugi's claimed EXL3 upstream not publicly verifiable; turboderp public list has `exllama` (2,944★) only — **do not assume license/availability** |

---

## 6. SOP-19 Interposition + SOP-16 Historical Corpus Check

### 6.1 Turn-0 domain-stripped interposition (exact tool run)

`python3 -I -B tools/portal_ingest_interpose.py --title "Wave34 Inkling-2-Mini LookAtMyQuant + 2611.36205 + 2610.18649 + Flagship Scaling" --text "<primitives>" --json` → **`WAVE34_INKLING_INTERPOSE.json`**. Result: **5/7 pillars hit**, RAG available:

- **optimization_quantization (12):** convex_covering_packing, discrete_sign_pruning_mask, zeroth_order_evolution_perturbation, asymptotic_crossover_finite_regime → archive S110/S111/S132/S132b (Weft/Cayley).
- **architecture_silicon (6):** fast_transform_fourier_hadamard, recurrent_loop_state_transport, hardware_memory_sparsity → S117/S123/S126/S128.
- **bio_connectome (4):** neural_belief_message_passing (TRMP ↔ S102/S162 MaleCNS BP), evolutionary_population_plasticity.
- **physical_engineering (1)** + **verification_swarm (1)**.
- Direct RAG hits: **S78 Engram-LoRA capacity**, **S45 SSD expert-streaming roofline**, **S183c Inkling FormA**, `ahrazzle/SiliQwen-3.0`, **S59 E8-vs-A16 Hadamard law**, S244 lattice isotropy, S74 siliquant-hf-publisher.

### 6.2 Our exact current flagship state (HF API + local tracks, read-only)

**HF `ahrazzle` (29 public models; key flagships):**

| Release | Base | Format / bpw | Exact size | Notes |
|---|---|---|---|---|
| **SiliQwen-3.0** | Qwen2.5-1.5B-Instruct (`989aa798…`) | `.slqw v2` mixed **U-1 4.5bpw + MXFP8 8.25bpw = 4.7304 bpw**, SECDED(72,64)+IRIS | **912,714,688 B** weights | 0-bpw k_bias RoPE separation; KV `H_8×Had.16.3` **3.0625 bpw**; B=1@128K in 1686.44 MiB arena |
| **SiliGemma-3.0** | **google/gemma-4-E4B-it** (8B total/4.5B eff) | `.slgb v4` **4.5 bpw base + 8.5 bpw sensitive**, 100% SECDED | **3,042,551,676 B** (`gemma4_e4b_farkas_v4.slgb`, sha256 `6cab2be2…`) | 57 zero-spill sm_86 kernels; KV 3.0625 bpw |
| **Silqing-2.0** | thinkingmachines/Inkling-2-Mini | `.slqi` **3.6828 bpw** payload (S240: 11,999,476,128 B incl. fp16 scales) | **12,067,738,528 B** container (11.239 GiB) | **T=32768 K=3 in 6.122 GiB static VRAM**; 36.47 tok/s B=1; 40/40 passkey; AVX-512 cold pool; split-KV parity 3.529e-05 |
| SiliInkling-2-Mini-FormA | Inkling-2-Mini | FormA (U8-dominant packed) | 13,319,603,645 elements | S183c |
| SiliSphere-2.0 | custom | SphereMap lineage | 1,630,750 elements | tiny architecture flagship |
| Qwen2.5-{0.5,1.5,3}B / SmolLM2-360M Siliquant-A16-BlockH4-{QuadLPT,QuadSnake,…} | various | **siliquant-hf-v1** (qham11+qquot+CSR, **~+0.91 bpw metadata**) | 3.0–4.5 bpw | archival format vs bare-metal exact 3.0/4.5 |

**Local prior art directly on-topic (read-only verified):**
- **Track S183** (`DOSSIER_INKLING2_MINI_ROOFLINE.md`): exact Inkling architecture + pure-ℚ roofline on this machine; streaming-quant peak RAM 12.99 GiB; H1 pins 1,910/3,072 experts @3bpw (Zipf-1 hit 91.16%); **B\*=2 CPU-AVX512-vs-PCIe crossover**; G₃(ρ)=1+ρ+ρ² loop-noise gate ρ\*=(√5−1)/2 explains MXFP8 exit layers.
- **Track S240** (`STAGE1_REPORT.md`, EXP-Q117b): **LAMQ asymmetric-sensitivity transfer already executed** on real Inkling-2-Mini: Silqing-2.1 **8,304,163,644 B @2.5487 bpw** (−30.8% vs Silqing-2.0) but **WT2 PPL 9.567 vs 7.752, GSM8K NLL 1.5339 vs 1.3895, ARC 79.69% vs 82.81%** → `KG-SL21-2/3=False` (**HONEST_PARTIAL_KILL**). Inverted matched-byte null nearly identical (9.515 PPL) ⇒ allocation direction didn't matter at that budget.
- **Track S251** (audit log S2/S2B, 2026-12-01): zero-bit SwiGLU **(P,S) cortical folding** `p_coact_bh` beats standard Block-Hadamard **3/3 real LLMs @3.0 bpw** (SmolLM2 −5.85 PPL, Qwen0.5B −1.11, Qwen1.5B 3/3 wins), G0 FP32 invariance 5.98e-8 PASS, G2 polarity PASS, G3 combined PASS; **strict >2σ null gate FALSIFIED at 1.5B** (random (P,S)+BH itself helps via global RHT outlier dispersal). S252: unsigned-Hadamard constructive-interference obstruction on positively-correlated channels ⇒ **scale homophily + signed Rademacher flip required**.

---

## 7. PI Insight Steelman — Ambitious Qwen & Gemma Flagships on RTX 3080 8 GiB + 31 GiB

> "If we managed to get Inkling-2-Mini in this machine, surely we can be more ambitious with the Qwen and Gemma models we work with rather than the tiny models we've published as our flagships this far."

**Verdict: TRUE for Qwen (1.5B → 9B/14B dense, 27B/35B-A3B hybrid), TRUE for Gemma (E4B → 12B dense, 26B-A4B MoE, 31B hybrid).** Exact arithmetic below (`w34_feasibility.py`, pure `Fraction`, 3× `-I` byte-identical PASS; full tables in `w34_feasibility_results.json`). Budgets: **VRAM usable 7.2 GiB = 38,654,705,664/5 B**; host model budget **31 − 12 = 19 GiB**; workspace 256 MiB; KV at 4K/8K; scale overhead fp16/128-group = 0.125 bpw. All param totals from live HF safetensors metadata; all repos **apache-2.0, gated=false** (verified per-repo).

### 7.1 Candidate architecture table (live-verified)

| Repo ID | Params (exact) | Type | h / L / heads / KV / hd | Attention | MoE |
|---|---:|---|---|---|---|
| `Qwen/Qwen3.5-4B` | 4,659,865,088 | dense hybrid | 2560/32/16/4/256 | 8 full + 24 linear (gated Δnet, 32 v-heads 128×128) | — |
| `Qwen/Qwen3.5-9B` | 9,653,104,368 | dense hybrid | 4096/32/16/4/256 | 8 full + 24 linear | — |
| `Qwen/Qwen3.5-27B` | 27,781,427,952 | dense hybrid | 5120/64/24/4/256 | 16 full + 48 linear (48 v-heads) | — |
| `Qwen/Qwen3.8-27B` | 27,781,427,952 | dense hybrid | identical to Qwen3.5-27B (untied embed) | 16 full + 48 linear | — |
| `Qwen/Qwen3-14B` | 14,768,307,200 | dense | 5120/40/40/8/128 | all full | — |
| `Qwen/Qwen3-30B-A3B` | 30,532,122,624 | MoE | 2048/48/32/4/128 | all full | 128 experts top-8, inter 768 |
| `Qwen/Qwen3.5-35B-A3B` | 35,951,822,704 | MoE hybrid | 2048/40/16/2/256 | 10 full + 30 linear | 256 experts top-8, inter 512 + shared 512 |
| `google/gemma-4-E4B-it` | 7,996,156,490 | dense MatFormer | 2560/42/8/2/256 | 7 full + 35 SWA(512); 18 KV-shared layers | — (8B total/4.5B eff) |
| `google/gemma-4-12B-it` | 11,959,730,224 | dense | 3840/48/16/8/256 | 8 full (1 global KV head×512) + 40 SWA(1024); **K=V shared** | — |
| `google/gemma-4-26B-A4B-it` | 25,805,936,206 | MoE | 2816/30/16/8/256 | 5 full (2 global KV×512) + 25 SWA(1024); K=V | 128 experts **top_k_experts=8**, inter 704 |
| `google/gemma-4-31B-it` | 31,273,088,876 | dense | 5376/60/32/16/256 | 10 full (4 global KV×512) + 50 SWA(1024); K=V | — |
| `thinkingmachines/Inkling-2-Mini` | 26,386,412,544 | MoE looped | 2304/24(×3 core)/24/8/128 | 20 SWA + 4 full (48 logical) | 128 top-8, inter 1152 |

Qwen3.8-27B created 2026-08-05 (sha `37561816e66b5b9153b1b64c10968c18c1e6f4a0`); Qwen3.5-27B created 2026-02-24 (sha `81a287ca484a5e71148f5beb7f367bb5286d70f9`) — **same architecture & param count; Qwen3.8 is the newer post-training refresh and the exact base LAMQ validated at 2.1 bpw**. Gemma-4 family created 2026-03-11 (31B sha `842da379…`, 26B-A4B sha `4d7ae498…`), 12B 2026-05-23 (sha `43c9d014…`). **Gemma-4 is Apache-2.0 (live-verified), no gating** — unlike Gemma-3's custom license.

### 7.2 Pure-VRAM inference footprint (weights + 0.125 bpw scales + KV + 256 MiB workspace ≤ 7.2 GiB)

Selected rows @4K ctx (full 6-bpw × 12-model × 2-ctx × 2-KV matrix in JSON):

| Model | 1.5 bpw | 2.0 bpw | 2.5 bpw | 3.0 bpw | 3.5 bpw | 4.0 bpw |
|---|---|---|---|---|---|---|
| Qwen3.5-4B | 1.28 ✅ | 1.55 ✅ | 1.82 ✅ | 2.09 ✅ | 2.37 ✅ | 2.64 ✅ |
| **Qwen3.5-9B** | 2.23 ✅ | 2.79 ✅ | 3.35 ✅ | 3.91 ✅ | 4.47 ✅ | **5.03 ✅** |
| Qwen3-14B | 3.67 ✅ | 4.53 ✅ | 5.39 ✅ | 6.25 ✅ | **7.11 ✅** | 7.97 ❌ |
| **gemma-4-12B-it** | 2.70 ✅ | 3.40 ✅ | 4.09 ✅ | 4.79 ✅ | 5.49 ✅ | **6.18 ✅** |
| gemma-4-E4B-it | 1.83 ✅ | 2.30 ✅ | 2.77 ✅ | 3.23 ✅ | 3.70 ✅ | 4.16 ✅ |
| **gemma-4-26B-A4B-it** | 5.27 ✅ | **6.77 ✅** | 8.27 ❌ | 9.78 ❌ | 11.28 ❌ | 12.78 ❌ |
| Qwen3.5-27B / Qwen3.8-27B | **5.83 ✅** | 7.44 ❌ (7.18 ✅ w/ 3.0625bpw KV) | 9.06 ❌ | 10.68 ❌ | 12.29 ❌ | 13.91 ❌ |
| gemma-4-31B-it | **6.71 ✅** | 8.53 ❌ | 10.35 ❌ | 12.17 ❌ | 13.99 ❌ | 15.82 ❌ |
| Qwen3-30B-A3B | 6.40 ✅ | 8.18 ❌ | 9.96 ❌ | 11.73 ❌ | 13.51 ❌ | 15.29 ❌ |
| Qwen3.5-35B-A3B | 7.16 ✅ | 9.25 ❌ | 11.34 ❌ | 13.44 ❌ | 15.53 ❌ | 17.62 ❌ |
| Inkling-2-Mini | 5.52 ✅ | **7.06 ✅** | 8.60 ❌ | 10.13 ❌ | 11.67 ❌ | 13.20 ❌ |

(GiB totals, BF16 KV; ✅ = fits 7.2 GiB. Hybrid-linear Qwen3.5 KV is tiny: 27B = 64 KiB/token full-attn + 72 MiB fixed Δnet state; Gemma-4 K=V sharing + SWA caps KV at 560 MiB @4K for 31B.)

### 7.3 Hybrid GPU+RAM MoE (4.5 bpw backbone pinned VRAM + 3.0625 bpw KV@4K + hot experts VRAM, cold in host RAM)

| Model | exp bpw | Hot experts fit | Cold host | Host ≤19 GiB |
|---|---:|---|---:|---|
| **gemma-4-26B-A4B** | 2.0 | **3,619/3,840 (94.2%)** | 0.325 GiB | ✅ |
| gemma-4-26B-A4B | 3.0 | 2,461/3,840 (64.1%) | 2.984 GiB | ✅ |
| Inkling-2-Mini | 2.0 | 2,974/3,072 (96.8%) | 0.193 GiB | ✅ |
| Inkling-2-Mini | 3.0 | 2,022/3,072 (65.8%) | 3.042 GiB | ✅ |
| Qwen3-30B-A3B | 2.0 | 5,181/6,144 (84.3%) | 1.124 GiB | ✅ |
| Qwen3-30B-A3B | 3.0 | 3,523/6,144 (57.3%) | 4.499 GiB | ✅ |
| Qwen3.5-35B-A3B | 2.0 | 6,317/10,240 (61.7%) | 3.053 GiB | ✅ |
| Qwen3.5-35B-A3B | 3.0 | 4,295/10,240 (41.9%) | 6.804 GiB | ✅ |

All VRAM totals ≤ 7.200 GiB by construction. S183's measured Zipf-1 hit rates (91.16% @62% residency) and **B\*=2 AVX-512-cold-vs-PCIe crossover** apply: at B=1 decode, cold experts should execute on **CPU AVX-512** (114 µs/expert) not PCIe-shipped (195 µs); LAMQ's iPhone result (96.83% hit with 34% residency + trained routers) shows **flash-aware router distillation** can push hit rates far above Zipf priors — a concrete, falsifiable upgrade path for Silqing/SiliQwen-MoE.

### 7.4 Quantization/calibration pass feasibility on THIS machine (streaming layer-by-layer)

Peak host RAM = quantized output + largest BF16 tensor + 512 MiB; disk = source BF16 + output. **All 12 models PASS** both budgets:

| Model | →3 bpw peak RAM | Disk needed | Fits 19 GiB / 699 GiB |
|---|---:|---:|---|
| Qwen3.5-4B | 3.38 GiB | 10.4 GiB | ✅/✅ |
| Qwen3.5-9B | 5.91 GiB | 21.5 GiB | ✅/✅ |
| Qwen3-14B | 7.32 GiB | 32.9 GiB | ✅/✅ |
| gemma-4-E4B | 4.66 GiB | 17.8 GiB | ✅/✅ |
| gemma-4-12B | 6.73 GiB | 26.6 GiB | ✅/✅ |
| gemma-4-26B-A4B | 11.26 GiB | 57.5 GiB | ✅/✅ |
| Qwen3.5-27B / 3.8-27B | 12.98 GiB | 61.9 GiB | ✅/✅ |
| Qwen3-30B-A3B | 12.19 GiB | 68.0 GiB | ✅/✅ |
| gemma-4-31B | 14.50 GiB | 69.6 GiB | ✅/✅ |
| Qwen3.5-35B-A3B | 14.53 GiB | 80.0 GiB | ✅/✅ |
| Inkling-2-Mini | 10.96 GiB | 58.7 GiB | ✅/✅ (S183 measured plan: 12.99 GiB) |

NVMe read floor for 27B BF16 source: 55.6 GB / 3 GB/s ≈ 18.5 s (compute dominates). **Wall-time estimate (not measured):** LAMQ's full sensitivity-measure pass took ~50 min for 2,312 measurements on SmolLM2-360M (L40S); scaling measurement count ~×70 for 27B ⇒ full LAMQ-style measure is **multi-day on one GPU** — but our SiliQuant A16 zero-cal / BlockH4 path needs **no per-piece KL measurement** (S68 zero-cal adaptive router), so a straight streaming A16 quant of 27B is plausibly **1–3 GPU-hours** (estimate; prereg must measure). LAMQ2's 4,000-step proximal distillation = 2.7 B200-hours for 4B ⇒ **not affordable at 27B on this card**; attention-only LoRA-QAT (§7.5) is the affordable subset.

### 7.5 Post-quantization fine-tuning / LoRA-QAT (drost mechanics transferred)

Drost recipe = **freeze quantized experts, LoRA only BF16 attention+unembed, exact FP32 merge**. GPU-resident cost model: 3 bpw base + quantized KV@4K + adapter(bf16) + grads(bf16) + Adam(fp32 m,v) + 512 MiB activations:

| Model | r32 trainable (attn-only) | Adapter | Total VRAM need | Fits 7.2 GiB |
|---|---:|---:|---:|---|
| Qwen3.5-4B | 5,242,880 | 10.5 MB | 2.28 GiB | ✅ |
| **Qwen3.5-9B** | 6,815,744 | 13.6 MB | **4.12 GiB** | ✅ |
| **Qwen3-14B** | 41,943,040 | 83.9 MB | **6.46 GiB** | ✅ |
| gemma-4-E4B | 20,643,840 | 41.3 MB | 3.65 GiB | ✅ |
| **gemma-4-12B** | 42,467,328 | 84.9 MB | **5.36 GiB** | ✅ |
| Qwen3.5-27B / 3.8-27B | 17,825,792 | 35.7 MB | 10.87 GiB | ❌ (needs CPU-offloaded base or 1.5 bpw base) |
| gemma-4-31B | 88,473,600 | 176.9 MB | 12.97 GiB | ❌ |
| gemma-4-26B-A4B | 22,609,920 | 45.2 MB | 10.17 GiB | ❌ |
| Qwen3-30B-A3B | 26,738,688 | 53.5 MB | 11.98 GiB | ❌ |
| Qwen3.5-35B-A3B | 5,570,560 (10 full layers only) | 11.1 MB | 13.66 GiB | ❌ |
| Inkling-2-Mini | 21,037,056 (6 proj × 24L) | 42.1 MB | 10.39 GiB | ❌ (drost trains on Tinker, merges locally — consistent) |

**Conclusion:** local LoRA-QAT is feasible **today** for Qwen3.5-9B, Qwen3-14B, Gemma-4-12B/E4B with frozen quantized experts; for 27B+ the honest paths are (a) Tinker-style cloud train + local exact merge (drost), (b) CPU-offloaded base + GPU adapters (slow, unmeasured), or (c) our **0-backprop ES readout** line (S167/S175, ceiling 18.92 dB) which needs no optimizer states. Qwen3.5's linear-attention layers have different projection geometry (conservatively excluded above) — adapting them is an open experiment, not a claim.

### 7.6 Decode roofline upper bounds (356.68 GB/s measured STREAM; weights VRAM-resident; bounds, NOT measured)

@3 bpw: Qwen3.5-4B 196 tok/s · E4B 114 · **Qwen3.5-9B 94.6** · **gemma-4-12B 76.3** · Qwen3-14B 61.8 · gemma-4-26B-A4B 35.4 · Inkling 34.6 · **Qwen3.8-27B 32.9** · gemma-4-31B 29.2 · Qwen3.5-35B-A3B 25.4. (Real Silqing-2.0 measured 36.47 tok/s B=1 K=3 vs 34.6 bound @3bpw — our engine already runs near the bandwidth roofline; the bound ignores KV/activation traffic so treat as optimistic.)

### 7.7 LookAtMyQuant vs SiliQuant/SphereMap + S251 (P,S) — operator comparison

| Dimension | LAMQ (verified) | SiliQuant/SphereMap ours (verified local) | Transfer verdict |
|---|---|---|---|
| Code family | trellis/NVFP4, row trellis, e-means codebooks, 4KB SRAM hashed block-vector trellis; 9 methods as opgraph programs | A16/E8 lattice + Block-H4/Had.16.3 rotation, QuadLPT/QuadSnake, V120/V720 spherical KV | Different codebooks; **S59 exact E8-vs-A16 law** governs when each wins |
| Allocation | per-piece KL sensitivity → knapsack; per-row Fisher (digit-weighted 10×); embed freq buckets; **per-layer KV codes** | zero-cal adaptive BlockH4 router (S68), proj-type uniform, HYST residency | **S240 already tried LAMQ-style asymmetric allocation on Inkling: quality kill-gates FAILED at 2.55 bpw** ⇒ average-KL allocation alone is not the win |
| Post-quant repair | 4,000-step proximal distillation, re-quant each layer once from original; mid-training bit realloc at byte parity | S251 **(P,S) zero-bit SwiGLU folding** (0.000 bpw, 0 ns): p_coact_bh beats plain BH 3/3 real LLMs @3bpw; signed anti-clustering required (S252 obstruction) | **Complementary:** LAMQ repairs *codes with gradients*; S251 repairs *channel geometry for free*. Untried combination: (P,S) folding **before** trellis/A16 allocation on 9B–27B flagships |
| MoE residency | calls-per-byte hot/cold + **trained flash-aware routers** (cold-byte penalty) + L18 PKM/EB-tree residual memory | HYST_2 dwell + Zipf priors + AVX-512 cold compute (B*=2) | **Router distillation is the concrete gap**: LAMQ cut cold traffic 3× at 96.5% quality retention; our Silqing uses unmodified routers |
| KV | q4/q8 global KV, fp8 option; Kintsugi q4_0 9 KiB/tok | H_8×Had.16.3 3.0625 bpw (49 B/head), V720-64B, 0-bpw k_bias | Ours already finer (3.06 vs 4 bpw) + ECC; keep |
| Integrity | none published | SECDED(72,64) inline 0-extra-parity + IRIS + Freivalds | Our differentiator; keep |
| Task-targeted repair | Kintsugi: "repair where tasks break, not where averages look" (AppWorld parity at 2.444 bpw) | S240 inverted-null showed average metrics don't separate allocations | **Adopt task-break localization as the allocation objective** (needs per-task sensitivity, not just KL) |

---

## 8. Concrete Candidate Ranking for Next Flagship Releases

**Qwen track (replace Qwen2.5-1.5B flagship):**
1. **`Qwen/Qwen3.5-9B` @ 3.0–4.0 bpw SiliQuant A16, fully VRAM-resident** — 3.91–5.03 GiB total @4K, roofline ~95 tok/s @3bpw, local LoRA-QAT fits (4.12 GiB), apache-2.0 ungated, hybrid-linear KV = 152 MiB @4K. **Best effort/reward ratio; 6.4× our current Qwen flagship params.**
2. **`Qwen/Qwen3.8-27B` @ 2.0 bpw + quantized KV (7.18 GiB, razor-thin) or 1.5 bpw pure / 2–3 bpw hot-cold hybrid** — the exact base LAMQ validated at 2.1 bpw with original-matching math; external anchor `shinmegamiboson/Qwen3.8-27B-LookAtMyQuant-7.2GB` exists for public head-to-head. 18.5× current flagship params. Prefer Qwen3.8 over Qwen3.5-27B (newer refresh, identical architecture, LAMQ-validated).
3. `Qwen/Qwen3-14B` @ ≤3.5 bpw pure-VRAM — all-full-attention fallback if hybrid-linear kernels prove hard on sm_86 (KV 640 MiB @4K).
4. `Qwen/Qwen3.5-35B-A3B` @2 bpw hybrid (61.7% hot) — largest MoE, but linear-attention + 256-expert routing is new kernel surface; stage after #1/#2.

**Gemma track (extend SiliGemma beyond E4B):**
1. **`google/gemma-4-12B-it` @ 3.0–4.0 bpw fully VRAM-resident** — 4.79–6.18 GiB, K=V-shared KV (192 MiB @4K), local LoRA-QAT fits (5.36 GiB), apache-2.0 ungated. **Direct 12B dense flagship, 1.5× E4B total params at similar footprint.**
2. **`google/gemma-4-26B-A4B-it` @ 2.0 bpw fully VRAM-resident (6.77 GiB!) or 3 bpw hybrid (64% hot)** — 25.8B MoE in 8 GiB is the headline ambition; 128 experts top-8, SWA+K=V keeps KV at 140 MiB @4K; expert geometry (inter 704) maps cleanly to our per-expert atomic residency unit.
3. `google/gemma-4-31B-it` @1.5 bpw pure (6.71 GiB) or hot/cold dense-layer streaming — quality risk at 1.5 bpw dense is high (LAMQ Inkling all-in-RAM 3.9 GB collapsed to 46.68%); treat as stretch with task-break repair.

**Cross-cutting preregistered differentiators vs LAMQ/Kintsugi:** SECDED+IRIS integrity, 3.0625 bpw rotated KV, 0-bpw k_bias, S251 (P,S) folding at 0 bpw, and **flash-aware router distillation** (the one LAMQ operator we have not yet transferred — S240 transferred allocation only). See `WAVE34_PREREG_DRAFT.md` (EXP-Q121).

## 9. Novelty Tagging (conservative, SOP/Law-4)

- **N0:** GMoE operators, TRMP machinery, LAMQ compiler/trellis/proximal recipe, Kintsugi EXL3+task-repair, drost LoRA mechanics — all full-text verified public prior art (papers/repos fetched above).
- **N0 internally:** LAMQ-style asymmetric allocation on Inkling (**S240 executed, partial kill**); Inkling roofline/hot-cold (**S183/Silqing-2.0 shipped**); (P,S) folding (**S251 Stage-2/2B audited**, strict null gate falsified at 1.5B).
- **N1 candidates (pending prereg execution + prior-art check):** (a) **(P,S) folding × trellis/A16 allocation interaction** on 9B–27B dense hybrid-linear models (untried combination); (b) **flash-aware router distillation with cold-byte penalty transferred to SECDED-protected hot/cold MoE on 8 GiB** (LAMQ has it on Apple Silicon; our S240 did not include router training); (c) **task-break-localized allocation** (Kintsugi objective) with exact byte-parity nulls. None claimed until EXP-Q121 gates run.

## 10. Limitations & Honest Boundaries

- All quality numbers for LAMQ/Kintsugi/drost/GMoE/TRMP are **their published claims**, fetched full-text but **not independently re-run** (no weights loaded by design). Our feasibility numbers are **exact arithmetic bounds/estimates**, not measured throughput (roofline bounds labeled; wall-times labeled estimates).
- `2610.18649` PDF is **v2**; v1 not separately fetched (abs confirms both exist). GMoE appendix E hyperparameters read partially (main-text specs sufficient for claims cited).
- Qwen3.5/Gemma-4 param totals include vision towers (text-only subtraction not computed per-tensor; matrix is conservative upper bound). E4B KV-sharing layout approximated (18 shared layers assumed sliding). LoRA trainable counts for Qwen3.5 cover full-attention layers only (linear-attention projections excluded, conservative).
- `turboderp/exllamav3` 404 — EXL3 upstream unverifiable; no license assumptions made. `rel-int/TRMP` has no detected license file — reuse requires clarification.
- Current MemAvailable was 14 GiB at scan; the 19 GiB host budget assumes reclaimable buff/cache (14 GiB) — prereg must re-check `MemAvailable` before any large streaming pass.
- Shared ledgers untouched (queue/audit read-only); all writes confined to `scratch/`. Temp PDF deleted after extraction. 0 subagents, 0 Claude, 0 torch model loads, 0 CAPTCHA/login/paywall bypasses.

## 11. Artifact Index

| File | Content |
|---|---|
| `scratch/WAVE34_INKLING_FLAGSHIP_REPORT.md` | this report |
| `scratch/WAVE34_INKLING_DAG.json` | 28-node/28-edge cycle-safe public link DAG |
| `scratch/WAVE34_INKLING_INTERPOSE.json` | SOP-19 tool output (5/7 pillars, RAG hits) |
| `scratch/WAVE34_PREREG_DRAFT.md` | EXP-Q121 falsifiable preregistration |
| `scratch/w34_feasibility.py` + `w34_feasibility_results.json` + `w34_feas_run{1,2,3}.txt` | exact byte math, 3× -I identical |
| `scratch/w34_build_dag.py` | DAG builder (DFS cycle check) |
| `scratch/w34_*` (READMEs, configs, trees, abs/HTML/text, drost mirror, safetensors metadata) | raw fetch evidence |
