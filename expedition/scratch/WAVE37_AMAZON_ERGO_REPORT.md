# WAVE-37 / Portal 347 — Amazon Ergo (`Amazon-FMR/amazon-ergo` + `aws.amazon.com/products/ergo/`)

**Date:** 2026-12-01 · **Mode:** single autonomous researcher, CPU-only, metadata + small text/code files ONLY (zero weight downloads, zero CAPTCHA bypass) · **Law-4 default:** `N0` (all mechanisms prior art; combination/scale novelty only) · **Scout:** ONE `HfApi()` + `urllib` + `ThreadPoolExecutor(8)` pass (`scratch/fetch_amazon_ergo.py`, 3.63 s) + one follow-up pass (tensor index, license, launch blog, Bedrock card, SGLang/vLLM, GitHub SOP-9, SOP-19 gate).

**Evidence:** `scratch/WAVE37_AMAZON_ERGO_RAW.json` (full dump incl. configs/READMEs/LICENSE/index anatomy/follow-up texts) · `scratch/WAVE37_AMAZON_ERGO_DAG.json` (**60 N / 197 E**, cycle-safe visited-set DAG) · `scratch/WAVE37_AMAZON_ERGO_INTERPOSE.json` (SOP-19 gate, rc 0).

---

## 1. Complete Model Lineup & Licensing (exact, commit-pinned)

HF org `Amazon-FMR` (Amazon Frontier Model Research): **4 models / 0 datasets / 0 spaces / 1 collection**. Collection `Amazon-FMR/amazon-ergo` resolves to slug `amazon-ergo-6b09f0bc828a466fc4df1e1e` (API 200). Release date **2026-12-01** (launch blog + Bedrock card). No `Amazon-FMR` GitHub org discovered; no arXiv tech report at launch ("Ergo Frontier Model Safety Report" forthcoming; EU-AI-Act training-content summary PDF shipped in-repo).

| Repo | Commit SHA | Total params | Active | Dtype breakdown (safetensors) | Disk bytes | Shards | Ctx / Vocab |
|---|---|---|---|---|---|---|---|
| `Amazon-FMR/Ergo` (MXFP4 flagship) | `5700ec7df58ec686f71aff5705e640c03aa530f9` | 1,105,550,933,760 | 55B | F32 2,283,306,752 · BF16 20,935,868,416 · U8(MXFP4) 1,082,331,758,592 | 626,100,593,969 (626 GB) | 65 | 1,048,576 / 262,144 |
| `Amazon-FMR/Ergo-bf16` (master) | `f47e685ec4b5095a0880e05cc514a4026859f9ed` | 1,105,550,933,760 | 55B | F32 2,283,306,752 · BF16 1,103,267,627,008 | 2,215,775,065,924 (2.22 TB) | 65 | same |
| `Amazon-FMR/Ergo-mxfp8` | `badd2eca7a6b08fac13d11766c3b207084f7737c` | 1,139,373,801,216 (incl. 33,822,867,456 U8 scale bytes) | 55B | F32 2,283,306,752 · BF16 20,935,868,416 · F8_E4M3 1,082,331,758,592 · U8 33,822,867,456 | 1,167,266,185,192 (1.17 TB) | 65 | same |
| `Amazon-FMR/Ergo-dspark` (speculative draft) | `dd6ea892381880c614a3b6167efb37ebd6dc781f` | 3,238,110,721 | dense | BF16 single `model.safetensors` | 6,476,239,357 (6.48 GB) | 1 | 1,048,576 / 262,144 |

Byte-math checks (exact): MXFP4 = 1,082,331,758,592×0.5 + BF16×2 + F32×4 + E8M0 scales (÷32) = 625,993,710,592 B ≈ disk 626.1 GB ✓. MXFP8 = F8×1 + scales 33.82 GB + BF16/F32 ✓. Routed-expert logical count = 63 layers × 256 experts × 2 matrices × 8192 × 4096 = **1,082,331,758,592 exactly** ⇒ **non-gated 2-matrix experts** (no SwiGLU gate), independently confirmed by vLLM recipe: "256 non-gated **ReLU²** experts (top-8)".

**License — `amazon-ergo-open-weight-license` (`LICENSE.md`, 6,416 B, identical across repos):** MIT-style grant (use/run/deploy/copy/fine-tune/modify/merge/publish/distribute/sublicense/sell) subject to: (1) license inclusion; (2) Exhibit A Acceptable Use Policy (dated 2026-12-01: standard harms prohibitions + **no circumventing safety/alignment**, <18 not intended, not for EU-AI-Act Art. 6 high-risk); (3) **MaaS clause: aggregate gross revenue > US$20,000,000 in any consecutive 12 months ⇒ separate written agreement with Amazon required** for Model-as-a-Service (third-party inference/fine-tuning API); internal use, research, non-MaaS commercial, and component-use in own products exempt; (4) **no reverse-engineering/reconstruction of training data**; (5–6) as-is / liability cap. Entity: Amazon Media EU S.à r.l. (EEA/CH/UK) else Amazon.com Services LLC. **For expedition:** weight redistribution (e.g., ahrazzle mirrors) is permitted with license+AUP inclusion; we are far below the MaaS threshold; clause 4 aligns with our corpus provenance discipline. NOT OSI (field-of-use + revenue conditions) — same handling class as desert-ant-labs (Portal 346) but **more permissive** (explicit sell/sublicense grant).

**Reported benchmarks (README, † = independent public leaderboard):** FMR-Bench AI SWE **65.4** (Kimi K3.1 Pro 58.6, Inkling 2 Small 51.3, GLM 5.3 44.3), Ultra-Long-Horizon **20.5**, Code Quality **32.1**; DeepSWE 74.2 (Kimi **77.9**), FrontierSWE v2 **31.5** (best), Terminal-Bench 4.0 46.2 (Kimi **63.3**), ProgramBench 23.5 (Kimi 24.1), TB-Science 21.3 (Kimi 35.7), FrontierML 24.5 (Kimi 29.6), AutomationBench-AA 70.0† (Kimi 73.3†), GDPval-AA 86.2 (Kimi 89.0), Briefcase-AA Elo 1615† (Kimi 1672†). Bedrock: **>400 output tok/s**, Turbo **2,200 tok/s** (limited preview, DSpark-backed); $1/M input, $0.03/M cached input, $3/M output; ZDR+ZOA on Nitro. vLLM recipe: **~200 output tok/s/GPU at 100 tok/s/user** (1K/1K) with DSpark on two 4-GPU GB300 trays (DP2×TP4), default 4×GB300 NVL4 TP4+EP MXFP4. Knowledge cutoff: **June 2026 (README) vs May 2026 (Bedrock model card) — documented discrepancy** (SOP-23 candidate).

## 2. Exact Architectural Anatomy (config.json + `model.safetensors.index.json` tensor taxonomy + vLLM/SGLang; ZERO guessing)

**No `modeling_*.py` shipped** in any repo (transformers-native `ErgoForCausalLM`, `model_type: ergo`, `model_flavor: 55b`); anatomy below is from the 1,275-tensor weight map of `Ergo` @ `5700ec7d` + configs.

- **Macro:** 64 layers, hidden 8192. **Layer 0 dense** FFN (`feed_forward.up.weight`/`down.weight`, intermediate 32768, unquantized); **layers 1–63 MoE** (63 × 10 feed-forward tensors). Root: `tok_embeddings`, `output` (untied), `norm`.
- **Attention & sequence mixing:** fused `attention.wqkv` + `wo`; **GQA 64 Q / 8 KV heads**, head_dim 128; **QK-norm on every layer** (`q_norm`, `k_norm`); **hybrid SWA: `local_attention_window: 512`, `global_attention_every_n_layers: 4`** (48 local + 16 global), `global_attention_scale: null`; RoPE θ = 1e6, max positions 1,048,576; **no MLA / no KV latent** (`moe_latent_size: 0`; no latent tensors in index). KV math: 2×8×128×2 B = 4,096 B/token/layer ⇒ full-1M BF16 KV ≈ 16×1M×4 KB + 48×512×4 KB ≈ **68.8 GB** (hence SGLang HiCache + host-backed KV).
- **Normalization & residual geometry (distinctive):** per layer `attention_norm` + `ffn_norm` (pre) **and** `post_attention_norm` + `post_ffn_norm` (sandwich/post) **plus learnable `post_attention_residual.scale` and `post_ffn_residual.scale`** (64 each) — 4 norms + 2 residual scales per block; `rms_norm_eps: 1e-12`.
- **MoE routing:** 256 routed experts, **top-8 `sigmoid_topk`** (sigmoid scores → top-k → renormalize), `moe_routed_scaling_factor: 2.8284271247461903 = √8`; **`gate_kernel` + `router_bias` tensors ⇒ auxiliary-loss-free load balancing via per-expert bias updates (`moe_load_balance_strategy: deepseek`)**; routed expert intermediate 4096, **ReLU² non-gated** (2 matrices/expert); **1 shared expert, intermediate 8192 (2× routed), kept BF16 even in MXFP4/MXFP8 packs** (`shared_up_proj`/`shared_down_proj` have no `_scale` siblings); **per-expert output RMSNorm** (`expert_output_norm.scale`, `shared_expert_output_norm.scale`; `moe_expert_output_rms_norm: true`).
- **Embeddings/vocab:** 262,144 = 2^18, untied; F32 bucket 2.283B ≈ input embedding + routers + norms/scales; output head BF16.
- **Native precision:** MXFP4 (OCP microscaling: 4-bit weights, shared E8M0 exponent per 32-element block) flagship; MXFP8 E4M3 `activation_scheme: dynamic`, `weight_block_size: [1,32]`; BF16 master. Attention/shared-expert/embeddings stay high precision in quant packs (mixed-precision recipe).
- **MTP / speculative:** **no MTP head in target**; separate **DSpark draft** (`DSparkDraftModel`, `model_type: qwen3`, transformers 5.12.1): 5 layers, hidden 8192, FFN 16384, **SiLU**, GQA 64/8, head_dim 128, **sliding_window 32768 on all 5 layers**, RoPE θ 1e6, vocab 262,144 untied; **EAGLE-3-style target feature fusion from `target_layer_ids [1,16,31,46,61]` of the 64-layer target** via `projector_type: dspark`; **`block_size: 8`** draft tokens; **confidence head** (`confidence_head_alpha: 1.0`, `confidence_head_with_markov: true`) + **vanilla Markov head, `markov_rank: 256`** (low-rank token-transition operator); `mask_token_id: 4`. Ships `SHA256SUMS` (model `810d1b73e35a…`, config `38942926d974…`) — provenance practice convergent with ours.
- **Generation/chat:** `max_new_tokens: 131072`, eos [1, 248], temp 1.0 / top_p 0.99; `ErgoTokenizer` control-token template (`<ctrl0..100>`) with dedicated `reasoning_content` (always-on reasoning) and `tool_calls` fields; vLLM `--tool-call-parser ergo`.
- **Training/post-training recipe:** NOT published at launch (no tech report; safety report forthcoming; EU training-content summary PDF only). Safety post-training + prompt-injection resistance claimed in README; RL/distillation details unavailable — recorded as honest negative.

## 3. SOP-19 Interposition & SOP-16 Check

Domain-stripped primitives (exact, from configs/index/recipes) passed through `tools/portal_ingest_interpose.py` (rc 0, RAG-backed): `optimization_quantization` **score 4** — `convex_covering_packing` (quantization/codebook) + `discrete_sign_pruning_mask` (low-rank, mask, sparse ×3), archive anchors Track S110/S111 (Weft-Geosphere conservation), S132/S132b (Cayley weight editing); `architecture_silicon` **score 2** (speculative/multi-token + hardware-memory primitives), `pure_math_formal` **score 1** (lexical only — flagged, no operator claim); bio/heritage/physical/verification_swarm **0**. **Gate: 3/7 pillars, RAG available** (full matrix in `WAVE37_AMAZON_ERGO_INTERPOSE.json`). **SOP-16 Bayt al-Ḥikma:** no genuine heritage operator bridge claimed (lexical-only at best) — `N0`. Law-5 guard honored: candidates only, exact-operator-or-obstruction below.

## 4. Pillar A — EXP-Q121 / SiliQuant / 8 GiB RTX 3080 + 31 GiB RAM (Law-5 fit analysis)

**Fit verdict: NO Ergo model runs locally — strictly architecture-study.** Exact byte math:
- Flagship MXFP4 626 GB ≫ 8 GiB VRAM + 31 GiB RAM (20× host RAM). Even hypothetical **1.5–2 bpw** re-quant of 1.1T = 207–276 GB ≫ 31 GiB. Hot-expert offload ceiling: 55B active × 0.5 B = **27.5 GB/token** ⇒ STREAM ~356 GB/s → ~13 tok/s theoretical CPU ceiling; over PCIe ~25 GB/s → ~1 tok/s. SGLang's own offload recipe ("Host-backed experts on 2× NVIDIA DGX Station") assumes ~TB-scale coherent host memory — structural obstruction on our envelope.
- **DSpark 3.24B**: BF16 6.48 GB (6.03 GiB) barely fits 8 GiB VRAM; int8 ~3.24 GB fits — **but a draft model is useless without the 1.1T target's layer-[1,16,31,46,61] hidden states**. No standalone value.

**Direct transfers (exact operators, not vibes):**
1. **MXFP4 block-32 shared-exponent (E8M0) format ↔ SiliQuant Block-Hadamard G=64:** exact comparison arm — power-of-2 shared scale per 32 vs our Hadamard-rotated G=64 blocks; Ergo proves 4.25-bpw-class MoE serving at frontier quality (DeepSWE 74.2). Requant-parity methodology (BF16 master → MXFP4/MXFP8 published side-by-side) is a ready-made PTQ eval protocol for S253 arms.
2. **ReLU² non-gated experts = quantization-friendly FFN:** no gate×up product outliers; squared-ReLU activations are sparse and cheap (max(0,x)²) — candidate activation for Weft/SiliKernels expert kernels and for our own MoE micro-designs; removes SwiGLU's 3rd matrix (33% expert-param saving at equal width).
3. **Per-expert output RMSNorm + sandwich norms + learnable residual scales:** quantization-error containment geometry — normalize each expert's contribution before the weighted sum (bounds outlier expert damage under low-bit weights); directly testable in SiliQuant ablations.
4. **Hybrid SWA-512 + global-every-4:** exact KV reduction 48/64 layers bounded to 512 tokens — transfers to any long-context arm we build; at our scale the pattern costs nothing.
5. **`router_bias` aux-loss-free balancing ↔ Weft codebook-usage balancing:** same discrete bias-update operator on routing logits; cross-link to S254 router designs.
6. **DSpark confidence + rank-256 Markov acceptance head:** exact low-rank transition operator for speculative decoding — see Pillar B.

## 5. Pillar B — EXP-Q122 / Track S254 Micro-Model Fleet (<1M–25M CPU) & holosphere-15M

**Scales down cleanly (exact math):**
- **Top-8-of-256 sigmoid routing + bias balancing** → top-2-of-8 micro-MoE router: pure-ℚ implementable, Lean-formalizable (sigmoid monotone, top-k selection, bias update rule); candidate ensemble router for M2 vacuity-radar / M4 steelman-lens heads.
- **ReLU² FFN** → CPU-cheap activation for holosphere-15M and aletheia-* fleet (no exp, branchless, AVX-512 friendly).
- **Per-expert output RMSNorm** → mixture-output denoising at any width; eps 1e-12 transferable.
- **QK-norm** → tiny-width attention stability (known prior art, now frontier-validated at 1M ctx).
- **DSpark Markov head (rank 256) + confidence head** → **CPU speculative drafter for `aletheia-prover-0.5b`**: a rank-r token-pair transition matrix + acceptance-confidence gate is exactly the kind of small, verifiable operator our fleet ships; block-8 drafting with confidence-thresholded acceptance has an exact probabilistic acceptance bound (formalizable). Multi-layer target-feature fusion [1,16,31,46,61] scales down as "fuse 3–5 hidden layers of the 0.5B target".
- **SHA256SUMS-in-repo** provenance practice — already our discipline; convergent validation.

**Structural obstructions (Law-5 walls):**
- **Vocab ratio:** 262,144 vocab × 8192 hidden = 2.15B embedding params (0.19% of 1.1T). At 15M total, the same vocab would be 100× the budget ⇒ vocab must shrink (e.g., 4K–32K) or hash/tying — direct vocab transfer impossible.
- **Expert granularity:** 8192×4096 experts cannot exist at <25M; micro-MoE must collapse to ≤8 experts × ≤256 width — routing math transfers, capacity economics do not.
- **MXFP4 block-32 alignment:** tiny layers (<32-wide rows) waste scale bytes / need padding — int8 affine (our M1 recipe) remains the right micro format; MXFP4 pays off only at frontier width.
- **1M ctx / RoPE θ 1e6 / SWA-32768 draft window:** irrelevant at micro context lengths; no transfer needed.
- **F32 input embeddings:** luxury at 1.1T; at micro scale all-BF16/int8 is mandatory.

## 6. Pillar C — Upstream / Verification (SOP-23, license-respecting)

- **Open day-0 support PRs (Apache-2.0, public, `main`):** `sgl-project/sglang` **#54467** "[Feat] model: Add Day-0 support for Amazon Ergo" (open; doc PR #54468 closed), 39,266★; `vllm-project/vllm` **#71117** "[Model] Add Ergo support" (open; recipe PRs #71113/#71118 closed), 97,974★. Verifiable review targets: ReLU² expert kernel correctness, MXFP4 scale handling, SWA/global layer phase, DSpark fusion indexing.
- **Bug candidate (dspark):** `config.json` `auto_map: {"AutoModel": "dspark.DSparkDraftModel"}` but **no `dspark.py` exists in the repo** (6 files total) ⇒ `trust_remote_code=True` path fails; native transformers-5.12.1 support implied. Issue-worthy (repo license permits issues; verify native path first).
- **Doc discrepancy:** knowledge cutoff June 2026 (HF README) vs May 2026 (Bedrock model card).
- **License boundary:** weights redistribution allowed with license+AUP; $20M MaaS clause not triggered by research/static hosting; **no training-data reconstruction** (clause 4) — our synthetic-corpus discipline unaffected. No Amazon-FMR GitHub org ⇒ no direct code PR target; upstream work goes through SGLang/vLLM (Apache-2.0).

## 7. Law-4 / Law-5 Honesty Statement

`N0`: sigmoid top-k MoE + aux-free bias balancing (DeepSeek-V3 lineage), EAGLE-3-style multi-layer draft fusion, MXFP4/MXFP8 (OCP standards), ReLU² (prior art), hybrid SWA (Gemma/Mistral lineage), sandwich norms + residual scales (prior art), QK-norm (prior art). **Novelty = combination at 1.1T/55B scale + day-0 open ecosystem + DSpark confidence/Markov acceptance head**, not new mathematics. `N1` candidates (micro-MoE router formalization, Markov-acceptance bound, ReLU² quant-parity arm) are gated inside EXP-Q121/Q122 pending KG gates. No local inference claimed; zero weights downloaded; all numbers above are commit-pinned metadata or exact arithmetic on published counts.

**Negatives recorded:** 0 datasets / 0 spaces / 0 other collections under Amazon-FMR; no tech report/arXiv at launch; no Amazon-FMR GitHub org; AWS product page text is largely nav boilerplate (substance in README/blog/card); training recipe unpublished.
