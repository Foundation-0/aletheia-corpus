# PULI 1.5 — Full Portal Excavation Report
**SOP-18 / SOP-19 / SOP-25 / SOP-27 · Laws 1–5 · zero-skim**
Target: `https://loyal.ai/puli1.5` · Harvest date: session T⁰ · Analyst: `vibe/mistral-5-0-flash` (CPU-only)

---

## 1. Raw T⁰ Harvest (SOP-18)

### 1.1 Source artifacts preserved on disk
| Artifact | Path | Bytes |
|---|---|---|
| Raw HTML T⁰ | `raw_t0/puli15_page.html` | 69,094 |
| Clean extracted text | `raw_t0/puli15_text.md` | — |
| Link DAG | `raw_t0/link_dag.json` | — |
| HF model card (depth-1) | `depth1/hf_model_card.md` | 10,849 |
| NAL license (depth-1) | `depth1/LICENSE-NAL.txt` | 13,405 |
| `/6gb`, `/puli`, `/manifesto` pages | `depth1/*.html`, `depth1/*.txt` | — |
| HF repo source files (depth-2) | `depth2/{codec,packed_ops,fa,unpack,chat,puli_mlx,streaming}.py`, `pack.json`, `config.json` | — |
| HF API snapshots | `depth2/hf_api_puli15.json`, `depth2/hf_org_loyalai.json` | — |
| Interpose receipts | `interpose/op1..op6_*.json` | 6 files |

### 1.2 What Puli 1.5 is (verbatim claims)
- **"A 30B ternary model for local AI and personal assistants, built on Muse Glimmer 1.5 30B, in one 6.9 GB download. It keeps the 131K context, thinks before it answers and calls tools."** (loyal.ai/puli1.5, dated 24 December 2026)
- HF card: **"27.85B parameters · 131K context · Ternary weights · Thinking and tool calls · Text only"**
- **"8.0× smaller than the same model at 16 bits"** (55.71 GB → 6.9 GB); **"90% of the 16-bit scores, average over 7 tests"**
- Base model: `meta-models/Muse-Glimmer-1.5-30B` (Meta, Apache 2.0 + usage policy), pinned revision `4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa` (from `pack.json`). Vision parts removed; text-only.
- Loyal's weight modifications licensed under **No Anthropic License v1.0 (NAL)** — Anthropic/affiliates may not use it, nor use outputs to train/evaluate/improve Anthropic products.

### 1.3 Link DAG (depth-1/2 targets excavated)
```
loyal.ai/puli1.5 (T⁰)
├── huggingface.co/LoyalAI/Loyal-Puli-1.5-30B        [DEPTH-1: card + full file tree]
│   ├── README.md, LICENSE-NAL.txt, SHA256SUMS, USAGE_POLICY.md
│   ├── codec.py, packed_ops.py, fa.py, unpack.py, chat.py, puli_mlx.py, streaming.py  [DEPTH-2: SOURCE READ]
│   ├── pack.json, config.json, generation_config.json, chat_template.jinja          [DEPTH-2: READ]
│   ├── layer-00.st … layer-51.st, embedding.st, head.st, scales.st (packed weights)
│   └── → LoyalAI/Loyal-Puli-1.5-30B-GGUF (TQ1_G 7.6 GB, patched llama.cpp)
├── github.com/sierra-research/tau2-bench tree v0.2.0 (τ²-bench)   [eval harness ref]
├── github.com/sierra-research/tau2-bench tree v1.0.1 (τ³-bench)   [eval harness ref]
├── loyal.ai/6gb        [DEPTH-1: sibling 27B ternary model on Qwen 3.8 27B, 6.16 GB, 262K ctx]
├── loyal.ai/puli       [DEPTH-1: first Puli, 22 Dec 2026, on Muse Glimmer 30B]
├── loyal.ai/manifesto  [DEPTH-1: founder Sigil Wen, local-AI thesis]
└── loyal.ai/packofpups [org family page]
LoyalAI HF org (37 models enumerated): loyal-6gb (501k downloads), Underdog-Saluki-27B-1.0 (554k),
Loyal-Puli-1.5-30B-GGUF (28k), Pack-of-Pups, Underdog-Ternary-1.1, woof/bark/pii families…
```

---

## 2. Verbatim Benchmark Numbers (zero-skim capture)

### 2.1 Headline table (HF card; same harness, same prompts and seeds, 64K-token cap, empty reply = failure)
| Capability | Benchmark | Muse Glimmer 1.5 30B (16-bit) | Puli (on MG 30B) | **Puli 1.5** | Kept |
|---|---|---:|---:|---:|---:|
| Many tool calls at once | Underdog Tool Bench* | 92.0 | 64.0 | **91.0** | 99% |
| Tool calling | Underdog Bench* | 91.7 | 78.3 | **87.5** | 95% |
| Instruction following | IFEval | 93.7 | 84.3 | **88.2** | 94% |
| Solving user problems | τ²-bench v0.2.0 | 91.0 | 80.6 | **82.4** | 91% |
| Writing code | HumanEval+ (EvalPlus 0.3.1) | 93.9 | 76.2 | **82.9** | 88% |
| Reasoning, long stories | MuSR | 79.4 | 61.8 | **65.5** | 83% |
| Completing tasks | τ³-bench v1.0.1 (banking) | 81.8 | 62.0 | **66.3** | 81% |

\* Underdog Bench/Tool Bench are **Loyal's own tests built from BFCL tasks**: 120 cases (24 each of simple, multiple, parallel, parallel-multiple, irrelevance) and 100 multi-call cases (62 parallel + 38 parallel-multiple).

Scoring details (verbatim from card): τ²-bench 278 tasks, one graded attempt each — Puli 1.5 solved **229**, full model **253**. τ³-bench 374 tasks — **248** vs **306**; "Banking task 5 is left out for both models." Underdog Bench **105/120** vs 110; Underdog Tool Bench **91/100** vs 92. IFEval prompt-level loose accuracy on 541 prompts. MuSR = average of three sections, 756 questions. HumanEval+ 164 tasks — **136** vs **154**.

### 2.2 Terminal-Bench 2.1 (verbatim)
"On 27 randomly sampled tasks, Puli 1.5 solved **12**. The first Puli, the same size, solved **1**. The full Muse Glimmer 1.5 solved **14**, and the full Muse Glimmer 1.0 solved **7**. One try per task in Pi 1.10, with **2.5× the usual time limits**. **All four models ran at 16 bits on vLLM.** 9 tasks for Muse Glimmer 1.0 and 6 for Muse Glimmer 1.5 **failed to start and count as unsolved**, so their scores could be higher."

### 2.3 Size table (verbatim, decimal GB on disk)
| Part | Stored as | Puli 1.5 | At 16 bits |
|---|---|---:|---:|
| 312 attention and MLP projections, 24.99B weights | Ternary | 5.59 GB | 49.97 GB |
| Key and value projections | 4-bit | 0.10 GB | 0.35 GB |
| Output head | 4-bit | 0.71 GB | 2.69 GB |
| Token embeddings | 3-bit | 0.55 GB | 2.69 GB |
| Norms, tokenizer, loaders | BF16/text | 0.03 GB | 0.03 GB |
| **Total** | | **6.98 GB** | **55.74 GB** |

"The ternary projections are the query, attention output, attention gate and the three MLP projections in all 52 layers. **Each group of 128 weights has one logarithmic scale and eight two-bit gains, and every matrix is stored in a rotated basis.**" Format `glimmer-ternary-v1`, build stage `sustain_0006` (`pack.json`: `weights_bytes: 6953901944`, 52 layers).

### 2.4 Performance claims (verbatim)
- Mac (MLX, `puli_mlx.py`): "On an M5 Max it wrote **54 tokens a second** after a **0.5-second first token**, for a 94-token reply to a 163-token prompt, with **9.6 GB peak memory**. On our two test prompts its greedy output **matched the 16-bit model's token for token**." Ternary weights "kept at 2 bits each in memory."
- CUDA (`chat.py`): short chat peaked at **7.4 GB GPU memory on an H200**. Built with "PyTorch 2.14, Transformers 5.25.1 and Triton 3.8 on an H200."
- GGUF repo `LoyalAI/Loyal-Puli-1.5-30B-GGUF`: ternary **TQ1_G file 7.6 GB**, runs on llama.cpp "with the patch in that repo"; standard GGUFs 7.6–29.6 GB store weights unrotated.

---

## 3. Stage A → Stage B: Bare-Operator Distillation (Law 5)

All brand labels stripped. Six distinct core mechanisms extracted from source code (not just marketing copy):

### OP-1 — Blocked base-3 ternary codec (from `codec.py`, verified line-by-line)
- Weights ternarized to {−1,0,+1}; **128-weight blocks**.
- Per block: **128 base-3 digits packed 5-per-byte** (`packT`: `y[:,0]+3*y[:,1]+9*y[:,2]+27*y[:,3]+81*y[:,4]`; 3⁵=243≤256 → **1.6 bits/weight**, 95% of the log₂3=1.585 entropy bound).
- **One unsigned scale byte** per 128 weights: `sc = exp2((scale−128)/24) * r_row` — log₂ scale at **1/24-octave resolution**, bias 128, times a **per-output-row reference float** (`.r`).
- **Eight 2-bit gain indices** per block, LUT `{0.62, 0.86, 1.12, 1.48}` (`codec.py` lut; identical constants in Triton and Metal kernels), each gain covering **16 consecutive weights** (gain byte index `i//64`, shift `(i//16%4)*2` in `packed_ops.py`).
- Reconstructed weight: `w = trit × gain × scale`. Bit accounting: 1.6 + (1 byte scale + 2 bytes gains)/128 × 8 = **1.7875 bits/weight** → 24.99B × 1.7875/8 = **5.58 GB** ≈ card's 5.59 GB. ✓ internally consistent.

### OP-2 — 512-point Hadamard inference rotation + per-channel diagonal (from `codec.py`/`chat.py`/`puli_mlx.py`)
- `had()`: normalized 512×512 Hadamard (9 doubling iterations, `1/√512`; H@H=I so self-inverse). `rot(x) = x.reshape(-1,512) @ H`.
- Weights **stored in rotated basis**; at inference the **activation side** is transformed: `z = rot(x.float() * d)` then packed matmul (`chat.py` `Matrix.forward`). `.d` is a learned per-channel diagonal; unpack applies `w = rot(w) * d`.
- Metal fuses "sign/scale flip, 512-point Hadamard, reorder and cast in one step (was five separate ones)"; constant `0.044194173824159216 = 1/√512`.

### OP-3 — Low-rank residual correction (from `codec.py`)
- `if k+'.A' in d: w.addmm_(d[k+'.B'].float(), d[k+'.A'].float())` — **w += B @ A**, a LoRA-style low-rank float residual added after dequantization, on top of ternary base + diagonal + rotation.

### OP-4 — Decode-in-kernel matmul from packed bits (from `packed_ops.py`/`puli_mlx.py`)
- Triton `_weights`: loads 1 byte per 5 trits, extracts base-3 digits via div/mod by {1,3,9,27,81}, applies gain LUT and `exp2` scale **inside the kernel**; `_mv` computes row dot-products directly from packed storage (decode), `_expand` materializes per-matrix only for prefill.
- Metal `MULTIPLY` kernel: **bit-slip trick** — 2-bit trit codes recoded into the **sign + top-exponent bits of half floats** (`0xC000C000` mask), so masking a 32-bit word yields ready numbers (0,+2,−2) with **no conversion**; dot products accumulate straight from bit patterns, scaled ×0.5 × gain × scale. "Up to 8 tokens are multiplied straight from those bits… For longer prompt chunks each matrix is expanded to 16 bits just before use and dropped after."

### OP-5 — Sensitivity-stratified bit allocation (from card + `codec.py`)
- Ternary (1.6–1.8 bit): Q, O, attention-gate, 3× MLP projections (312 matrices, 24.99B weights).
- **4-bit**: K/V projections (per-64 scale, zero-point 7.5, nibble-packed) and lm_head. **3-bit**: token embeddings (8 values per 3 bytes, zero-point 3.5). **BF16**: all norms.

### OP-6 — Hybrid attention substrate (from `config.json`/`streaming.py`; inherited from base, must be preserved by quantization)
- 52 layers, hidden 6656, intermediate 19968, **32 Q heads / 2 KV heads (GQA 16:1)**, head_dim 128, vocab 202048, untied embeddings.
- Layer pattern **[sliding, sliding, sliding, full] × 13**: sliding = 2048-window, RoPE θ=500000, rotating KV cache keeping last 2047 entries; every 4th layer = **full attention with rope_theta=0 (NoPE)** + preallocated global KV.
- **Gated attention**: `x += post_attn_norm(o_proj(y * sigmoid(gate_proj(h))))`; **sandwich norms** around both sublayers; **qk-norm** with q scaled by **3.87**; **final logit softcap 20.0**; `output_multiplier 0.196`; advertised context 131K (max_position_embeddings 1M).

---

## 4. SOP-19 Interposition Matrix (7-pillar check; receipts in `interpose/`)

Tool: `portal_ingest_interpose.py` (schema `aletheia.turn0_interpose.v1`, Law-5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`).

| Op | SiliQuant/Weft | HoloSphere/SiliKernels | math0 | S102 | OptiFab | Aletheia | Bayt SOP-16 | Verdict |
|---|---|---|---|---|---|---|---|---|
| OP-1 ternary codec | **HIT score 3** (`convex_covering_packing`, `discrete_sign_pruning_mask`; RAG `track-s234-siliqwen-v3` EXACT_OPERATOR_VERIFIED) | — | — | — | — | — | — | **EXACT_OPERATOR convergence** |
| OP-2 Hadamard rotation | HIT score 2 | **HIT score 2** (`fast_transform_fourier_hadamard`; tracks S164/S156b/S126/S189) | — | — | — | — | — | **EXACT_OPERATOR convergence** |
| OP-3 low-rank residual | **HIT score 3** | HIT score 1 | — | — | — | — | — | **EXACT_OPERATOR convergence** |
| OP-4 decode-in-kernel | HIT score 2 | **HIT score 2** (`fast_transform_fourier_hadamard`, `gpu_tree_mcmc_swar_kernel`; RAG `ahrazzle/SiliGemma-2.0` VERIFIED) | — | — | — | — | — | **EXACT_OPERATOR convergence** |
| OP-5 bit allocation | **HIT score 5** (incl. `asymptotic_crossover_finite_regime`) | HIT 1 (`hardware_memory_sparsity`) | — | — | — | HIT 1 (`eval_governance_efficiency`) | — | **EXACT_OPERATOR convergence (3 pillars)** |
| OP-6 hybrid attention | HIT 1 | HIT 1 (`hardware_memory_sparsity`) | — | — | — | HIT 1 | HIT 1 (`signed_connectome_topology`) | candidate — substrate, not their invention |

No lexical smuggling detected: every HIT corresponds to a structural operator verified in source code. No sharp obstructions found against any pillar; OP-1/OP-5 directly extend SiliQuant's blocked-quantization line (BlockH4/BlockH8 tracks S67, SiliQwen S234) at lower bit-width with a base-3 entropy coding layer we do not yet have.

---

## 5. SOP-27 Recursive Why-Peel (T1–T4 false-bedrock sieve)

- **T1 (headline):** 30B class model in 6.9 GB keeping ~90% of 16-bit scores. *Why?* Weights are ternary + residuals, and decode runs from packed bits.
- **T2:** *Why does ternary retain 90%?* (a) Hadamard-512 rotation spreads outliers → uniform ternarization error; (b) per-16-weight 2-bit gains × per-128 log-scale give ~effective 5+ bits of amplitude resolution per small group (structured VQ, not scalar 1.58-bit); (c) low-rank B@A residual restores rank/precision; (d) sensitive tensors (K/V, head, embeddings, norms) keep 3–16 bits; (e) **undisclosed** quantization-aware training/distillation pipeline (stage `sustain_0006` implies iterated checkpoints; first Puli page says "We are still training it").
- **T3:** *Why is it fast/small at runtime?* Decode is memory-bound; at ~1.8 bits/weight the weight-traffic drops ~8×, so packed-bit matmul approaches compute-bound. The Metal bit-slip trick eliminates conversion overhead; Triton decodes inline on CUDA. Rotation fused into one kernel removes 4 extra passes.
- **T4 (certified bedrock):** **Rate–distortion theory.** A ternary weight needs ≥ log₂3 = 1.585 bits; base-3 packing of 5 trits/byte achieves 1.6 bits (95.3% of bound) — near-optimal entropy coding. The gain LUT {0.62, 0.86, 1.12, 1.48} is near-geometric (ratios 1.39/1.30/1.32), matching the 1/24-octave log-scale quantization — i.e., the codec is a **log-uniform structured vector quantizer with rotation (outlier spreading) and low-rank error feedback**. Nothing here violates information theory; the 90%-at-8× result is consistent with known QAT-at-~2-bit behavior *when* error-compensation (rotation + residual + mixed precision) is applied. The open scientific question is exclusively (T2e): the training recipe.

---

## 6. Steelman & Adversarial Critique (hidden confounds)

**Steelman (what they did genuinely well):**
1. Full source + format published (`codec.py`, kernels, `SHA256SUMS` verified loads, `unpack.py` asserts exactly 627 tensors / 55,709,561,856 bytes) — reproducibility of the *inference path* is real.
2. Honest benchmark hygiene in places: same prompts/seeds, 64K cap, empty-reply-counts-as-failure, per-test solve counts (229/278 etc.), version-pinned τ-bench, admitted Terminal-Bench startup failures.
3. `fa.py` validates their custom FlashAttention wrapper against SDPA reference **including backward gradients**, rel-err < 0.025, across 4 window configs.
4. First-Puli → Puli-1.5 delta is large and specific (Underdog Tool Bench 64.0 → 91.0), suggesting the recipe improved between checkpoints, not just the base model.

**Confounds / caveats (adversarial):**
1. **No training recipe disclosed anywhere.** No QAT/distillation objective, data, curriculum, or hyperparameters. The headline number is **not reproducible** from public artifacts; `sustain_0006` hints at a long private pipeline. This is the dominant gap.
2. **Terminal-Bench was run with all models unpacked to 16-bit on vLLM** — it validates the *weights*, not the packed kernels. The packed path's correctness evidence is "two test prompts matched token-for-token" — extremely weak.
3. **Terminal-Bench stats are noise-dominated**: n=27, single attempt, 12 vs 14 solved (σ≈2.6); 6–9 tasks failed to start for the full models and count as losses; 2.5× time limits.
4. **Underdog Bench/Tool Bench are self-built** BFCL-derived sets. First Puli scored **149% of its own 16-bit base** on Underdog Tool Bench (64.0 vs 43.0) — a red flag for base weakness or eval quirks; Puli 1.5's "99% kept" is measured on their own test.
5. **"90% average" is an unweighted mean of per-test ratios**; reasoning-heavy tests degrade most (MuSR 83%, τ³ 81%) — consistent with ternary hurting long-chain reasoning; tool-use retention (99%/95%) is the real strength.
6. **Eval-ordering choices**: banking task 5 excluded; τ² pinned to v0.2.0 while τ³ uses v1.0.1; loop-repair fallback (rewind, ban token, then top-32 @ T=0.8 sampling) introduces nondeterminism not present in the 16-bit baseline comparison.
7. **Performance numbers are short-generation, batch-1** (94-token reply): memory-bound decode flattering; no long-context prefill throughput, no concurrency numbers. M5 Max ≠ M1 Max; H200 ≠ RTX 3080.
8. **Fragility**: packed runner calls internal `torch.ops.aten._flash_attention_forward` ("can change between PyTorch releases"); GGUF route needs a **patched llama.cpp**; format `glimmer-ternary-v1` readable only by their loaders.
9. NAL license restricts Anthropic use of weights and outputs — relevant for any downstream eval-harness integration.

---

## 7. Top Falsifiable Transfers / Learnings (prioritized)

| # | Transfer | Target in our stack | Falsifiable test |
|---|---|---|---|
| 1 | **Base-3 entropy packing (5 trits/byte) + per-16 2-bit gain LUT + per-128 1-byte log₂ scale + per-row reference** — a complete ~1.79 bit/weight codec with published bit-exact decode | `SiliQuant` / `WD-CSD v6` codec for `Spark-X2.6-4B`, `Nemotron-3.5-Decision-8B` | Implement decoder from `codec.py`; verify bit-exact reconstruction on a 4B model; measure kept-score vs our current BlockH4 at matched GB |
| 2 | **Hadamard-512 rotation on activation side + learned per-channel diagonal d, fused into one kernel** (converges with HoloSphere FWHT tracks S164/S156b) | `HoloSphere` / `SiliKernels` (CUDA + Metal) | Port fused rot-512 kernel; measure ternarization MSE with/without rotation+diagonal on our checkpoints |
| 3 | **Low-rank residual B@A on ternary base** — capacity recovery at ~free cost; pairs with our zero-backprop LoRA-ES line (track S175d) | `SiliQuant` + LoRA-ES | Train low-rank residual on frozen ternary 4B via LoRA-ES on RTX 3080; measure tool-use benchmark recovery |
| 4 | **Sensitivity-stratified bit allocation table** (K/V 4-bit, head 4-bit, embed 3-bit, norms BF16) | `SiliQuant` config search / `SphereMap-v2` | Sweep allocation on Nemotron-3.5-Decision-8B; test hypothesis "K/V and head are the sensitive tensors at ≤2 bit bulk" |
| 5 | **Verification discipline**: SHA256 verify-before-load, exact tensor-count/byte-total assertions, custom-attention validated vs SDPA reference incl. backward, deterministic loop-repair decoding | Our eval/verification pillar (`Aletheia`, eval governance) | Adopt as checklist in `Dory 2.0` eval harness; add packed-path-vs-unpacked parity tests (their gap #2) |
| 6 | **SOP-23 opportunity**: GGUF TQ1_G requires a llama.cpp patch → upstream PR candidate; `Loyal-Puli-1.5-30B-GGUF` (7.6 GB) evaluable on M1 Max (and borderline on RTX 3080 10 GB with small ctx) | Community + our hardware eval | Build patched llama.cpp, run τ²-bench subset on M1 Max; file PR upstream if patch is clean |

---

## 8. Honest Gaps in This Excavation
- Weight binaries (`.st` files, 6.95 GB) not downloaded — codec verified from source, not from tensor inspection.
- GGUF repo patch content and first-Puli card not fully excavated (depth-2 candidates if needed).
- No independent replication of any benchmark number was possible; all numbers are as-published.
- The training recipe (the actual source of the 90% retention) is undisclosed by Loyal AI — treated as the central open question, not assumed.
