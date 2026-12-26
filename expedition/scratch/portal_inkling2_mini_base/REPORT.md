# Portal Excavation Report — `P711` / `LPI-142`
## Thinking Machines Lab `inkling-2-mini-base`

**Target URL:** `https://thinkingmachines.ai/news/inkling-2-mini-base/`
**Excavation date:** 2026-12-18
**Compliance:** H4 — zero Claude tools/APIs. Pure curl/python urllib + HF public API. No multi-GB weight downloads.

---

## 1. Executive Summary

Inkling 2 Mini Base is a **26.4B-parameter multimodal looped Mixture-of-Experts base transformer** released by Thinking Machines Lab on **December 11, 2026** under **Apache 2.0**. It is the pre-SFT/RL checkpoint from which the post-trained Inkling 2 Mini assistant was derived. The architecture is novel: 24 stored layers with the middle 12 looped 3× (48 layer applications), 128 routed experts with top-8 routing, hybrid local/global attention, and native NVFP4/MXFP8 training. The model is natively multimodal (image+text in, text out) with a 512K context window.

**Local 8 GiB VRAM verdict: DOES NOT FIT natively.** Even at pure INT4 the 26.4B weights require ~12.3 GiB; the as-shipped mixed NVFP4/MXFP8 checkpoint is 18.18 GiB. Manufacturer recommends 32GB+ VRAM.

---

## 2. Exact Architecture Spec (from HF `config.json`)

### Text decoder (`inkling2_loop_text`)

| Parameter | Value |
|---|---|
| `model_type` | `inkling2_loop` (custom, not in standard HF transformers) |
| `architectures` | `Inkling2LoopForConditionalGeneration` |
| `dtype` | `bfloat16` (config); shipped as mixed NVFP4+MXFP8 |
| `hidden_size` | 2304 |
| `num_hidden_layers` | 24 |
| `num_attention_heads` | 24 |
| `num_key_value_heads` | 8 (GQA, 3:1 ratio) |
| `head_dim` | 128 |
| `intermediate_size` (per expert) | 1152 |
| `n_routed_experts` | 128 |
| `num_experts_per_tok` | 8 (top-8 routing) |
| `n_shared_experts` | 0 |
| `vocab_size` | 201024 (unpadded: 200058) |
| `model_max_length` | 524288 (512K context) |
| `rms_norm_eps` | 1e-06 |
| `sliding_window_size` | 1024 (local attention layers) |
| `local_layer_ids` | 21 of 24 layers use sliding-window attention |
| `final_logit_softcapping` | 30.0 |
| `mlp_gate_softcap` | 4.0 |
| `mlp_up_softcap` | 25.0 |
| `route_scale` | 8.0 |
| `qk_l2_clip_threshold` | 22.627 (≈ 16√2) |
| `use_value_norm_no_gamma` | true |
| `sconv_kernel_size` | 4 (short convolution) |

### Loop configuration (`loop_config`)

| Parameter | Value |
|---|---|
| `core_start` | 6 (layer index) |
| `core_end` | 18 (layer index) |
| `num_passes` | 3 |
| `gate_rank` | 64 (low-rank learned inter-pass gate) |
| `is_varloop` | false (fixed 3-pass; varloop variant is separate model) |

**Looping semantics:** Layers 0–5 (prelude) run once → layers 6–17 (blocks 2 & 3) run 3× with shared weights → layers 18–23 (final block) run once. Total: 48 layer applications from 24 stored layers. Inter-pass communication via learned gate (rank-64) + attention residuals (each pass reads previous pass outputs as "message").

### Vision encoder (`inkling2_vision`)

| Parameter | Value |
|---|---|
| `hidden_size` | 1024 |
| `num_hidden_layers` | 23 |
| `num_attention_heads` | 16 |
| `mlp_ratio` | 4.0 |
| `native_patch_size` | 20 |
| `temporal_patch_size` | 2 |
| `projection_hidden_dim` | 4096 (projects into text hidden space) |
| `posemb_grid_size` | 32 |

### Parameter counts

| Metric | Value |
|---|---|
| Total parameters | **26.4B** |
| Active params/token (single pass) | **3.4B** |
| Active params/token (3 loop passes) | **5.4B** |
| Expert params | 128 experts × 8 active = 16/128 = 12.5% routed |

### Tokenizer

| Parameter | Value |
|---|---|
| Class | `PreTrainedTokenizerFast` (tiktoken backend) |
| EOS token | `<\|endoftext\|>` (id: 199999) |
| PAD token | `<\|unused\|>` (id: 199998) |
| BOS token | None |

---

## 3. Training Lineage (base → post-trained)

```
Pretraining (raw web + multimodal, trillions of tokens)
    │
    ├── Start: 384 experts (sparsity 48, top-8 routing)
    │
    ├── MIDTRAINING PRUNE: 2/3 experts removed (384 → 128, most-used retained)
    │
    ├── HEALING: 1T tokens distilled from larger internal Inkling teacher
    │       │
    │       └──► INKLING 2 MINI BASE ◄─── THIS CHECKPOINT (Apache 2.0, open weights)
    │               │
    │               ├── SFT (similar data mix to Inkling 2 Small)
    │               │
    │               ├── RL: 2.2T tokens over 2,000 steps + on-policy distillation
    │               │
    │               └──► INKLING 2 MINI (post-trained assistant)
    │
    └── Native quantization throughout: NVFP4 (4-bit) expert layers,
        MXFP8 (8-bit) last 4 layers — zero conversion loss at deployment
```

**Key implication:** The base checkpoint's token distribution partly reflects the larger teacher model (from healing distillation), not just pretraining data. This makes base→post-trained diffing slightly confounded — the "base" is already a distilled artifact.

---

## 4. License & ToS

| Item | Detail |
|---|---|
| License | **Apache 2.0** (verified from HF `cardData.license` and `LICENSE` file) |
| License link | `https://www.apache.org/licenses/LICENSE-2.0` |
| Acceptable Use Policy | `https://thinkingmachines.ai/model-acceptable-use-policy/` |
| Training Data Doc | `https://thinkingmachines.ai/training-data-documentation/` |
| Terms of Service | `https://thinkingmachines.ai/legal/terms/` |
| Tinker Serving Addendum | `https://thinkingmachines.ai/legal/tinker-serving-addendum/` |
| Redistribution | Apache 2.0 permits redistribution, modification, commercial use |
| Safety note | No built-in guardrails; not for direct end-user deployment |

---

## 5. Weight Size & VRAM Footprint Analysis

**Local hardware:** NVIDIA GeForce RTX 3080 Laptop GPU, **8 GiB VRAM** (7892 MiB free), **31 GiB RAM** (18 GiB available).

### On-disk size (from `model.safetensors.index.json`)

| Metric | Value |
|---|---|
| Total safetensors bytes | 19,525,870,752 |
| In GB (decimal) | 19.53 GB |
| In GiB (binary) | **18.18 GiB** |
| Number of tensors | 1,244 |
| Shards | 1 (`model-00001-of-00001.safetensors`) |
| Precision | Mixed NVFP4 (4-bit) + MXFP8 (8-bit) via ModelOpt |

### Theoretical VRAM footprints (all 26.4B params resident — required for MoE)

| Precision | Bits/param | Weight VRAM | Fits 8 GiB? |
|---|---|---|---|
| BF16 / FP16 | 16 | 49.17 GiB | NO |
| MXFP8 / FP8 | 8 | 24.59 GiB | NO |
| NVFP4 / INT4 | 4 | 12.29 GiB | NO |
| INT3 | 3 | 9.22 GiB | NO |
| INT2 | 2 | 6.15 GiB | YES (weights only, no KV cache/activations) |
| **As-shipped (mixed NVFP4+MXFP8)** | ~5.5 avg | **18.18 GiB** | **NO** |

### Verdict

**DOES NOT FIT on 8 GiB VRAM natively.**

- Even aggressive pure-INT4 quantization of all 26.4B params = 12.29 GiB weights alone, before KV cache (512K context × 24 layers × 8 KV heads × 128 dim × 2 bytes ≈ massive) or activations.
- Realistic minimum for inference: **~16+ GiB VRAM** (INT4 weights + modest KV cache).
- Manufacturer recommendation: **32GB+ VRAM** (DGX Spark with 128GB is the reference platform).
- CPU offload on 31 GiB RAM is technically possible (18.18 GiB checkpoint < 18 GiB available RAM) but inference would be extremely slow due to PCIe transfer bottleneck per MoE expert routing decision.
- Community GGUF quants exist (`DevQuasar/thinkingmachines.Inkling-2-Mini-GGUF`) but are for the post-trained sibling, not the base.

---

## 6. Outbound Link DAG (depth 0→2)

Full machine-readable DAG saved to `link_dag.json`. Summary:

### Depth 0 — Root
- `https://thinkingmachines.ai/news/inkling-2-mini-base/` — announcement article

### Depth 1 — Direct outbound (17 unique non-asset URLs)

| URL | Type | Significance |
|---|---|---|
| `huggingface.co/thinkingmachines/Inkling-2-Mini-Base` | HF model | **Primary weight repository** (Apache 2.0, 10,130 downloads) |
| `thinkingmachines.ai/model-card/inkling-2-mini-base/` | Model card | Full official spec sheet |
| `thinkingmachines.ai/news/inkling-2-mini/` | Sibling article | Post-trained counterpart (SFT+RL from this base) |
| `huggingface.co/thinkingmachines/Inkling-2-Mini` | HF model | Post-trained sibling (545,754 downloads) |
| `huggingface.co/thinkingmachines/TML-d24-varloop-research` | HF model | Variable-loop (1-5 pass) research variant (21,288 downloads) |
| `huggingface.co/thinkingmachines/Inkling-2-Small` | HF model | Larger sibling (225,130 downloads) |
| `tinker-docs.thinkingmachines.ai` | Docs | LoRA fine-tuning + completion API |
| `github.com/thinking-machines-lab/tinker-cookbook` | GitHub | Fine-tuning recipes and examples |
| `thinkingmachines.ai/legal/terms/` | Legal | ToS |
| `thinkingmachines.ai/legal/tinker-serving-addendum/` | Legal | Tinker-specific terms |
| `thinkingmachines.ai/model-acceptable-use-policy/` | Legal | AUP (referenced from HF README) |
| `thinkingmachines.ai/training-data-documentation/` | Legal | Training data provenance |
| `thinkingmachines.ai/news/introducing-inkling/` | Sibling | Original Inkling line |
| `thinkingmachines.ai/news/inkling-2-small/` | Sibling | Inkling 2 Small announcement |
| `thinkingmachines.ai/news/zero-train-inference-mismatch/` | Research | Train/inference mismatch article |
| `arxiv.org/abs/2511.01689` | Paper | Model Spec Midtraining (Li et al., 2026) |
| `arxiv.org/abs/2605.02087` | Paper | Referenced research |
| `alignment.anthropic.com/2026/psm/` | External | Persona Selection Model (Marks/Lindsey/Olah) |
| `lesswrong.com/posts/vJFdjigzmcXMhNTsx/simulators` | External | Simulators (janus, 2022) |
| `generative.ink/posts/loom-interface-to-the-multiverse/` | External | Loom — base model branching generation |

### Depth 2 — Nested (from HF repo and sibling pages)
- `config.json`, `model.safetensors.index.json`, `tokenizer_config.json`, `generation_config.json`, `hf_quant_config.json` (raw HF files)
- `DevQuasar/thinkingmachines.Inkling-2-Mini-GGUF` (community GGUF quants, 4,962 downloads)
- Full HF organization ecosystem: 9 first-party models + 4 community quant repos

---

## 7. SOP-19 Turn-0 Interposition Results

Full output: `sop19_interpose.json`

### Pillar matrix: **2/7 pillars hit**

| Pillar | Score | Matched primitives | Archive nodes |
|---|---|---|---|
| **Optimization & Quantization** (SiliQuant/Weft) | **5** | `discrete_sign_pruning_mask` ("pruned"), `zeroth_order_evolution_perturbation` ("fine-tuning", "post-training" ×4) | Track S77 (Mellin-GLU × WSP-Gym × siliquant), Track S31 (weight-space misfolding DPI/BWI), Track S67 (BlockH4/CEER), Track S175d (LoRA-ES scaling) |
| **Architecture & Silicon** (HoloSphere/SiliKernels) | **2** | `recurrent_loop_state_transport` ("loop", "looped") | Track S164 (FWHT_256/Monarch-3 HoloSphere-V5), Track S126 (HoloEmit PTX/AVX-512), Track S156b (Monarch-16x16 bias), Track S189 (SiliSphere-V5) |
| Bio/Connectome | 0 | — | — |
| Historical Heritage | 0 | — | — |
| Physical Engineering | 0 | — | — |
| Pure Math & Formal | 0 | — | — |
| Verification Swarm | 0 | — | — |

### Direct RAG hits (cross-portal collisions)

| Node | Title | Relevance |
|---|---|---|
| `portal:P337` | `drost-ai/finetune-inkling-2-mini` (Wave-34 Track A, EXP-Q121 LoRA) | **Direct prior art** — LoRA fine-tuning of Inkling 2 Mini already excavated |
| `portal:P083` | Microsoft AI `Rocket` Asynchronous RL Infrastructure (`3T` MAI Base) | RL infrastructure patterns applicable to base→RL trajectories |
| `portal:P588` | `strata-engine/Qwen4-35B-A3B-Strata` Tiered | MoE tiered expert routing comparison |
| `portal:P084` | `SqueezeAILab/2DSD` Two-Dimensional Speculative | Speculative decoding for looped architectures |
| `portal:P100` | Offline Sleep-Time Recurrence Trilogy | Recurrent/looped state transport patterns |
| `track-s100` | Multi-Tokenizer / Protocol / Non-English Density Engine | Tokenizer analysis cross-reference |

### Cross-map to Moissanite-Labs repos

| Repo | Connection |
|---|---|
| `siliquant` | NVFP4 native training = extreme low-bit quantization; PC-WSC (H_a = H + aI) preconditioning directly applicable to NVFP4 expert weight distributions; Hadamard/FWHT transforms for 4-bit error feedback |
| `transverse-interp` | Base-vs-post-trained weight diffing: ΔW = W_posttrained − W_base across SFT+RL phases; weight-space Laplacian tr(L_ws ΔW G_b ΔW^T) for measuring post-training "distance" |
| `weft` | LoRA/rank-controlled adaptation from clean base; looped architecture = natural recurrent weight-sharing for weft-style conservation laws |
| `holosphere` | Looped transformer = recurrent state transport on hypersphere; FWHT/Monarch fast transforms for inter-pass gate (rank-64) computation |

---

## 8. SOP-27 Future-Back Analysis: Unique Experiments Enabled by Base + Post-Trained Pair

Having **both** an open base checkpoint (`Inkling-2-Mini-Base`) and its post-trained counterpart (`Inkling-2-Mini`) from the **same architecture, same pretraining, same pruning/healing** enables controlled experiments impossible with mismatched model pairs:

1. **Exact post-training delta isolation.** ΔW = W_instruct − W_base is a *clean* measurement of what SFT+RL changed, uncontaminated by architecture or pretraining differences. The pruning+healing step is shared, so it cancels out.

2. **Looped-transformer interpretability.** The 3-pass looped middle layers create recurrent computation graphs. Base vs. post-trained activation patterns across loop passes reveal how RL shapes internal reasoning trajectories vs. verbalized CoT.

3. **Native NVFP4 quantization research.** Both models were trained natively in 4-bit. This is the first open-weight pair where quantization-aware training effects can be isolated from post-hoc quantization damage.

4. **Controlled specialization trajectories.** Starting from the clean base, run matched LoRA fine-tunes (different ranks, different data mixtures) and compare against the "reference" post-trained model to decompose SFT vs. RL contributions.

5. **Monitorability scaling.** The variable-loop sibling (`TML-d24-varloop-research`) plus base plus post-trained forms a 3-point study of how looping depth interacts with post-training to affect CoT legibility and controllability.

---

## 9. Stage-1 Experiment Menu (ranked by EV/cost)

### Experiment 1 — Base-vs-Post-trained Weight-Space Laplacian Diffing (Highest EV)

**Hypothesis:** The weight-space Laplacian tr(L_ws ΔW G_b ΔW^T) between base and post-trained checkpoints will show structured low-rank concentration in attention projection matrices (not MoE experts), revealing that RL primarily reshapes attention routing rather than expert specialization.

**Method:**
- Download both `Inkling-2-Mini-Base` and `Inkling-2-Mini` safetensors ( ~20GB each, cloud or local with CPU offload)
- Compute ΔW per layer; project onto SiliQuant PC-WSC basis (H_a = H + aI)
- Compute weight-space Laplacian trace per layer block (prelude / looped-core / final)
- Compare against matched null: ΔW between two independent LoRA fine-tunes from the same base

**Hardware:** Cloud GPU with 48GB+ VRAM (1× RTX 6000 Ada or A6000) or CPU-only with 64GB RAM (slow but feasible for weight loading + linear algebra).

**Cost:** ~$20-50 cloud compute + 40GB download.

**Kill gate:** If tr(L_ws ΔW) for attention layers is not significantly higher (p < 0.01, Wilcoxon) than for MoE expert layers, reject the hypothesis. If the matched null (LoRA-LoRA diff) shows equivalent Laplacian concentration, the signal is not specific to SFT/RL.

**EV/cost rank:** #1 — directly leverages `transverse-interp` + `siliquant` existing tooling; cleanest possible ΔW (same architecture, same pretraining).

---

### Experiment 2 — Looped-Pass Activation Transport Analysis (Medium EV)

**Hypothesis:** Activation similarity between loop pass 1→2→3 in the base model will be significantly lower than in the post-trained model, indicating that RL compresses intra-loop computation into fewer effective passes.

**Method:**
- Run both models on identical prompts (e.g., 100 GPQA-style questions)
- Capture hidden states at each loop pass boundary (layers 6, 12, 18)
- Compute centered kernel alignment (CKA) between pass outputs
- Compare base vs. post-trained CKA decay rates across passes
- Matched null: CKA decay in `TML-d24-varloop-research` at 1 pass (no recurrence)

**Hardware:** Same cloud GPU as Exp 1 (can share the session).

**Cost:** Marginal (~$10 additional compute).

**Kill gate:** If CKA(pass1→pass2) base ≈ CKA(pass1→pass2) post-trained within 95% CI, looping behavior is not modified by post-training — reject. If varloop 1-pass CKA matches 3-pass CKA, the recurrence is not doing meaningful state transport.

**EV/cost rank:** #2 — novel measurement on a novel architecture; directly addresses TML's open question about looped monitorability.

---

### Experiment 3 — NVFP4 Native Quantization Error Feedback Study (Lower EV, highest novelty)

**Hypothesis:** Since Inkling 2 was trained natively in NVFP4, the quantization error distribution of its weights will exhibit lower kurtosis and more Gaussian-like tails than a post-hoc NVFP4 quantization of a BF16-trained model of similar size — validating that quantization-aware training fundamentally reshapes weight distributions in ways SiliQuant's Hadamard/FWHT error feedback can exploit.

**Method:**
- Extract expert weight matrices from Inkling-2-Mini-Base (native NVFP4)
- Compare against post-hoc NVFP4 quantization of a similar-size BF16 model (e.g., Qwen3.8-27B or Gemma-4-26B)
- Compute kurtosis, tail mass beyond 3σ, and Hadamard-domain energy compaction
- Test whether SiliQuant's Gaussian Hadamard tail modeling (atlas-lean#41883) fits native-NVFP4 weights better than post-hoc quantized weights

**Hardware:** CPU-only sufficient (weight distribution analysis, no inference needed). 64GB RAM recommended.

**Cost:** ~$0 compute (CPU only) + download costs.

**Kill gate:** If kurtosis and tail mass are statistically indistinguishable between native-NVFP4 and post-hoc-NVFP4 weights (KS test p > 0.05), native quantization training does not reshape weight distributions — reject and redirect to inference-only SiliQuant application.

**EV/cost rank:** #3 — zero GPU cost, but the hypothesis is more speculative and the comparison model is not perfectly matched.

---

## 10. Files Produced

| File | Description |
|---|---|
| `REPORT.md` | This document |
| `FINDINGS.md` | ≤35-line executive summary |
| `link_dag.json` | Full machine-readable link DAG (depth 0→2) |
| `sop19_interpose.json` | SOP-19 Turn-0 interposition output |
| `vram_analysis.json` | VRAM footprint calculations |
| `page.html` | Raw announcement page HTML |
| `model_card.html` / `.txt` | Official model card (raw + extracted text) |
| `sibling_mini.html` / `.txt` | Inkling 2 Mini sibling page (raw + extracted text) |
| `config.json` | HF model configuration |
| `hf_api.json` | HF API model metadata |
| `index.json` | Safetensors index (tensor map + total size) |
| `HF_README.md` | HF model card README |
| `tokenizer_config.json` | Tokenizer configuration |
