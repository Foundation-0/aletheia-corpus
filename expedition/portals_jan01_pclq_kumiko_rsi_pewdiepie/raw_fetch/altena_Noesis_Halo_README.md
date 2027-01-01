<h1 align="center">Noesis-Halo</h1>

<p align="center">
  <img alt="Version v2" src="https://img.shields.io/badge/version-v2-35505B?style=for-the-badge&labelColor=182D36">
  <img alt="Python 3.10+" src="https://img.shields.io/badge/Python-3.10%2B-35505B?style=for-the-badge&labelColor=182D36&logo=python&logoColor=white">
  <img alt="C++17 Zero-Dep" src="https://img.shields.io/badge/C%2B%2B17-Zero--Dep-35505B?style=for-the-badge&labelColor=182D36&logo=cplusplus&logoColor=white">
  <img alt="Memory Strict Total-O(1)" src="https://img.shields.io/badge/Memory-Strict_Total--O(1)-35505B?style=for-the-badge&labelColor=182D36">
  <a href="LICENSE"><img alt="License MIT" src="https://img.shields.io/badge/License-MIT-35505B?style=for-the-badge&labelColor=182D36"></a>
  <a href="docs/technical_report.md"><img alt="Docs Technical Report" src="https://img.shields.io/badge/Docs-Technical_Report-35505B?style=for-the-badge&labelColor=182D36&logo=readthedocs&logoColor=white"></a>
  <a href="https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2"><img alt="Hugging Face 30B INT4 v2" src="https://img.shields.io/badge/Hugging_Face-30B_INT4_v2-35505B?style=for-the-badge&labelColor=182D36&logo=huggingface&logoColor=white"></a>
</p>

<p align="center">
  <strong>Strict Total-O(1) KV-Cache &amp; Hierarchical Memory Retrofit for Frozen Pretrained LLMs</strong>
</p>

<p align="center">
  <strong>English</strong> ·
  <a href="README_ja.md">日本語</a>
</p>

<p align="center">
  <a href="docs/technical_report.md">Technical Report (EN)</a> ·
  <a href="docs/technical_report_ja.md">技術レポート (JA)</a> ·
  <a href="docs/strict_o1_total_memory_spec.md">Strict O(1) Spec</a> ·
  <a href="https://github.com/Altena-Works/llama.cpp-noesis">llama.cpp-noesis (C++17)</a> ·
  <a href="https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2">Muse-Glimmer 30B INT4 v2</a> ·
  <a href="https://github.com/Altena-Works/Noesis-Halo/tree/v1">v1 Archive</a>
</p>

**Noesis-Halo** is a long-context memory architecture and retrofit toolkit that attaches **Strict Total-O(1) memory** (`0 B` GPU VRAM growth, `0 B` Host RAM growth, `0 B` disk spill, and O(1) per-step retrieval) to any pretrained Hugging Face LLM while keeping **backbone weights 0-bit unchanged**.

It works across standard Decoder Transformers (Qwen2.5, Llama, GPT-2, etc.) as well as Hybrid SWA-Global, NoPE, Attention Softcap, GQA, and 30B INT4 Out-of-Core models (Gemma-3, Qwen3.5, LFM3, Muse-Glimmer 30B, etc.) strictly through read-only hooks and the standard `Cache` interface—with zero model-code modification.

- **Technical Report (full benchmarks, analysis & Q&A)**: [`docs/technical_report.md`](docs/technical_report.md) ([日本語](docs/technical_report_ja.md))
- **Strict Total-O(1) Design Specification**: [`docs/strict_o1_total_memory_spec.md`](docs/strict_o1_total_memory_spec.md)
- **Zero-Dependency C++17 Core & `llama.cpp` Integration**: [`cpp/include/llama-noesis-halo.h`](cpp/include/llama-noesis-halo.h) / [`Altena-Works/llama.cpp-noesis`](https://github.com/Altena-Works/llama.cpp-noesis)
- **30B INT4 Retrofitted Model Bundle (v2 Latest)**: [`4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2`](https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2) *(SafeTensors, 0-bit unchanged `meta-models/Muse-Glimmer-1.5-30B-INT4` backbone with integrated OOC `NeuralTopicGistEncoder`)* · [`Q4_K GGUF (14.61 GiB)`](https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2-GGUF)
- **Previous Release (v1 Archive)**: Git tag [`v1`](https://github.com/Altena-Works/Noesis-Halo/tree/v1) / HF [`4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo`](https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo)
- **Related Architecture (Zero-KV Native Pretraining)**: [`Altena-Works/Noesis`](https://github.com/Altena-Works/Noesis)

> **Status (2026-12-27 / Noesis-Halo v2)**: **Noesis-Halo v2** introduces the **6+1 typed bounded dictionary** (`DIRECTIVE / SPEAKER / CODE / ENTITY / DECISION / ANCHOR + general` with Tier-D Soft Floor), **natural-language counterfactual-swap abstention & implicit revision** (64K OOD `NL Abstain 0% → 100%`, `NL Implicit Revision 50% → 100%`), **42.2K 6-turn continuous dialogue `6/6 PASS`**, **0.5B–4B 6-model progressive scaling `47/48 (97.9%) > Full-KV 39/48 (81.2%)`**, **full `Muse-Glimmer-1.5-30B-INT4` v2 verification (`T=4096 +0.028%`, 64K `14/14 PASS`, integrated OOC Gist)**, **500M-token exhaustive C++17 verification (`Tier-XL 64×`, FP64 Cody-Waite RoPE, GPU KV Epoch Rebase `Δ0 MiB`, `31,250,000` actual pages `Δ0 B`, `18/18 PASS`)**, plus **`HarmonyThinkingGuard`** for thinking models and **0-bit BF16 Hybrid OOC** (`hybrid_ooc.py`) (see [§9 Verification Summary](#9-verification-summary-standard-llm--v1--v2)).

![Noesis-Halo v2 Architecture](docs/assets/architecture_noesis_halo_v2.png)

---

## 1. Design Principles & Non-Negotiable Hard Invariants

Noesis-Halo enforces seven hard invariants across all models and evaluations without exception (full specification in [`docs/strict_o1_total_memory_spec.md`](docs/strict_o1_total_memory_spec.md)):

| ID | Invariant | Formal Definition |
| :--- | :--- | :--- |
| **INV-1** | **0-bit Frozen Backbone** | SHA-256 digests of every upstream LLM weight tensor remain identical. Intervenes solely via read-only hooks and the `Cache` API without monkey-patching model code. |
| **INV-2** | **0-bit Short-Context Identity** | Before eviction occurs ( $`T \le W`$ ), recall, multiplicity masking, and auxiliary paths are completely bypassed, matching the base model with `diff_bits == 0`. |
| **INV-3** | **0-bit Zero-Lookahead Causality** | Logits at intra-chunk position $`t_0 + c`$ are bit-exact (`diff_bits == 0`) under arbitrary perturbations to future tokens $`t_0 + c'`$ ( $`c' > c`$ ). |
| **INV-4** | **Strict O(1) GPU VRAM** | After initialization, persistent GPU buffer growth from $`T = 4\text{K} \to 64\text{K} \to 1\text{M}+`$ is strictly **`0 bytes`**. |
| **INV-5** | **Strict O(1) Host RAM & `0 B` Disk** | All Host arrays are preallocated at fixed size (`0 bytes` growth), with disk spilling (e.g., SQLite) strictly forbidden (`0 bytes`). |
| **INV-6** | **Strict O(1) Per-Step Retrieval Time** | Scan budgets are strictly capped at $`N_{\text{tot}} = 2{,}048`$ blocks and $`N_{\text{ep}} = 256`$ episodes, keeping retrieval latency independent of $`T`$. |
| **INV-7** | **Chunk Invariance & `0%` Revoked Leakage** | `R → M → L` promotion and episode segmentation are bit-identical across streaming chunk widths $`C \in \{1, 4, 16, 32\}`$. `Revoked (11)` memories are masked to $`-\infty`$ across all paths (`0%` leak). |

![0-Bit Frozen Backbone Lock (Animated)](docs/assets/anim_01_zero_bit_lock.svg)

---

## 2. System Architecture

Noesis-Halo implements a 5-tier (Tier-0 through Tier-3) hierarchy (see the architecture diagram above): **keep recent context as raw KV, progressively coarsen distant context with phase-aligned RoPE, protect structured facts (directives, speakers, identifiers, code, decisions, anchors) in a 6+1 typed bounded dictionary + verbatim pinned tier, track mesoscale topic flow in an episode gist bank, and reconstruct relevant recall slots in O(1) at turn boundaries.**

### Dual-Path Unification
Under a single locked `StrictO1PyramidConfig` (`W=1024, S=4, K=512`, abstention gate always ON), two complementary paths coordinate automatically:

1. **Continuous Stream Path (CSR: Causal-Staircase Recall)**: Active during language modeling and continuous generation. Uses a zero-lookahead staircase mask and 2-stage Quest upper bounds to maintain near-lossless short-to-mid-range perplexity (`< +0.1%`).
2. **Boundary Reconstruction Path (Adaptive Per-Turn TBCR)**: Active at turn and query boundaries. Combines 4-channel asymmetric RRF (lexical dictionary, semantic centroid, Quest, episode gist) with a Dual Abstention Gate to restore only relevant historical blocks into the GPU Recall buffer in O(1) time.

---

## 3. Tier-by-Tier Design

### 3.1 Tier-0: GPU Working Desk (`StrictO1PyramidLayer`)
Implementation: [`tbcr_o1_controller.py`](o1_engram_retrofit/cache/tbcr_o1_controller.py)

- **Fixed Layout**: Applies `[Sink(S=4) | Recall(K=512) | RecentRing(W=1024)]` strictly to Global Attention layers ($`L_g`$ layers). Native SWA, Linear, and SSM layers are already O(1) and pass through untouched.
- **Zero-Weight-Edit $`+\log m_r`$ Injection via Shared Scratch Mask**:
  - Preallocates a single shared GPU scratch buffer (`[1, Hq_max, C_max, kv_max]`, ~`2–3.6 MiB`, independent of $`L_g`$).
  - Whenever Recall contains coarsened prototypes with multiplicity $`m_r > 1`$ (Tier-M / Tier-L), a `forward_pre_hook` swaps in the shared mask and `Cache.update()` adds $`+\log m_r`$ in-place strictly at valid positions.
  - Because `attention_mask` is applied after Attention Softcap and immediately before `softmax`, probability-mass conservation remains exact even on softcapped models (Gemma-3, Muse-Glimmer, etc.).

![Fixed GPU Desk & Hierarchical KV Pyramid (Animated)](docs/assets/anim_02_working_desk_pyramid.svg)

### 3.2 Tier-1: Hierarchical Coarsening KV Pyramid (`HostPyramidKV`)
Implementation: [`pyramid_kv.py`](o1_engram_retrofit/cache/pyramid_kv.py)

All offloaded Host memory is stored in a single contiguous fixed-width block array (`P = 16` slots per block, `slot_id ∈ [0, N_tot - 1]`; standard `O1-Std` profile uses $`N_{\text{tot}} = 2{,}048`$ blocks, while `O1-Lite` uses $`1{,}024`$ blocks):

| Tier | Fixed Blocks | Compression | Block Composition ($`P=16`$ slots) | Logical Span | Replacement Policy |
| :--- | :---: | :---: | :--- | :---: | :--- |
| **Tier-R** (Recent Raw) | `256` | `1×` | `16` raw INT8 KV slots (all $`m_s = 1`$) | `4,096` tok | FIFO ring (overflow stages to Tier-M) |
| **Tier-M** (Mid-Term Coarsened) | `512` | `4×` | `A_M=6` verbatim anchors ($`m=1`$) + `B_M=10` phase-aligned prototypes ($`\sum m = 58`$) | `32,768` tok | FIFO ring (overflow stages to Tier-L) |
| **Tier-L** (Long-Term Macro) | `1,024` | `16×` | `A_L=4` verbatim anchors ($`m=1`$) + `B_L=12` merged prototypes ($`\sum m = 252`$) | `262,144+` tok | Priority eviction (Salience × Access × 2-bit belief) |
| **Tier-D** (Verbatim Pinned) | `256` | `1×` | `16` verbatim INT8 KV slots for protected facts (all $`m_s = 1`$) | Arbitrary ($`T \to \infty`$) | 6+1 Soft Floor + Elastic 40 + 2-bit belief eviction |

Key mechanisms:
- **KIVI-Style Mixed INT8 Quantization**: Keys use **per-channel INT8** (`_quantize_int8_per_channel`) to preserve channel outliers; Values use **per-token symmetric INT8** (`_quantize_int8_sym`).
- **Chunk-Size-Invariant Promotion**: Evicted tokens seal into Tier-R strictly every `16` tokens; `4` Tier-R pages merge into `1` Tier-M block, and `4` Tier-M blocks merge into `1` Tier-L macro-block—ensuring bit-identical state regardless of streaming chunk size $`C`$.
- **Cross-Layer Synchronized Salience**: Computes a shared per-token importance score $`u_i`$ from identifier matches, normalized IDF, 70%-depth hidden-state norm, and Key norm to deterministically preserve verbatim anchors (`A_M=6`, `A_L=4`).
- **Phase-Aligned FP32 RoPE Coarsening & Multiplicity Conservation**: Background subgroups $`C_c`$ are rotated in FP32 to representative position $`p_c = \lfloor \sum m_i p_i / m_c \rceil`$ via relative rotation $`\tilde{k}_i = R(p_c - p_i) k_i`$ before multiplicity-weighted averaging (identity on NoPE layers), with $`+\log m_c`$ restoring exact attention mass ($`\sum_{s=0}^{15} m_{b,s} \in \{16, 64, 256\}`$).
- **Unified Fixed Indices**: Quest envelopes (`p_kmin / p_kmax`, fp16) and isolated/contextually smoothed semantic centroids (`sem_iso / sem_ctx`, fp16) update in-place inside preallocated arrays.

![Phase-Aligned FP32 RoPE Coarsening (Animated)](docs/assets/anim_03_rope_phase.svg)

### 3.3 Tier-2: Pure-RAM 6+1 Typed Bounded Identifier Dictionary (`BoundedIdentifierDict`)
Implementation: [`bounded_dict.py`](o1_engram_retrofit/cache/bounded_dict.py)

Deterministically preserves directives, speakers, code symbols, named entities, decisions, and temporal anchors that would otherwise blur under Tier-M/L coarsening—without an auxiliary LLM.

- **Dual-Partition 8-Way Set-Associative Fixed Hash Table**: `2,048 sets × 8 ways = 16,384` keys × up to `8` postings (`disk_spill_enabled = False` enforced in code). Separates structured identifiers (Table A) from general terms (Table B) so background prose cannot evict structured keys.
- **6+1 Typed Classes & Tier-D Soft Floor**: Guarantees minimum protected capacity for `DIRECTIVE / SPEAKER / CODE / ENTITY / DECISION / ANCHOR + general` plus a shared 40-slot Elastic pool, preventing starvation under 100-page single-class entity floods.
- **Generation-Number Validation (Zero-GC O(1) Invalidation)**: Overwriting block $`b`$ increments `block_gen[b]`, invalidating stale dictionary postings in O(1) via `post_gen != block_gen[b]`.
- **2-Bit Belief State & Active Revision / Revocation**:
  - `00 Empty` / `01 Active` / `10 Superseded` / `11 Revoked`
  - Automatically applies a `Superseded` penalty to older `Tier-D` blocks when explicit or implicit updates (`updated / changed / revised / instead`, etc.) arrive for the same entity.
  - Explicit `revoke` (`11`) is irreversible and hard-masked to $`-\infty`$ across every retrieval path.

![Tier-D Verbatim Bypass & 6+1 Soft Floor (Animated)](docs/assets/anim_04_tier_d_bypass.svg)

### 3.4 Tier-2.5: Compact Topic & Trajectory Bank (`EpisodeGistBank` + `NeuralTopicGistEncoder`)
Implementation: [`episode_gist.py`](o1_engram_retrofit/cache/episode_gist.py), [`gist_trainer.py`](o1_engram_retrofit/training/gist_trainer.py)

An O(1) auxiliary channel (Channel D) that tracks mesoscale topic context and discourse direction ("what is being discussed and where it moved") alongside TBCR's exact-fact core.

- **`EpisodeGistBank` (Fixed `N_ep = 256` Episodes)**:
  - Performs online causal topic-boundary detection on sealed 16-token pages (cosine similarity `< 0.30`, structural headers, or `12`-page cap) with exact chunk-size invariance.
  - Stores fixed-size arrays for topic centroid `ep_gist_vec`, head `ep_head_vec`, tail `ep_tail_vec`, **trajectory vector `ep_dir_vec = normalize(tail - head)`**, top-`16` lexical stems, and `4` date anchors.
- **`NeuralTopicGistEncoder` (Optional, Default ON, ~`0.5M–0.7M` Parameters)**:
  - Unlike external embedding models (BGE / E5 / SBERT), it never re-encodes raw text; it reuses the **backbone LLM's own 70%-depth hidden states**.
  - Architecture: background mean subtraction $`x = h - \mu_{\text{bg}}`$ → closed-form **spectral whitening projection** $`W_{\text{whiten}} \in \mathbb{R}^{256 \times D}`$ (All-but-the-Top + power-law isotropic cleanup) → **zero-initialized low-rank residual** $`B(\mathrm{SiLU}(A x))`$ (`rank = 64`, guaranteeing performance at least equal to analytical whitening) → $`L_2`$ unit-sphere normalization.
  - **Strict Anti-Benchmaxing Training**: Trained solely on general prose (WikiText-2 `train` / `validation`) via self-supervised first-half↔second-half paragraph contrast in `2–3 s`. Zero dialogue/QA benchmark data (LongMemEval, LoCoMo, etc.) is ever touched.
  - Automatically falls back to zero-parameter salience-weighted gist when no encoder weights are present.

### 3.5 Tier-3: Adaptive Boundary Reconstruction Controller (`TBCRStrictO1Controller`)
Implementation: [`tbcr_o1_controller.py`](o1_engram_retrofit/cache/tbcr_o1_controller.py)

At each query or turn boundary, runs a 6-step O(1) pipeline over all valid, non-`Revoked` blocks (at most `2,048`):

1. **4-Channel Asymmetric RRF + Gram-Schmidt Orthogonal Expansion + Per-Turn Continuity**:
   - **Channel A (Lexical)**: Specificity-weighted BM25 + Bigram over `BoundedIdentifierDict` (weight `1.1`)
   - **Channel B (Semantic + Gram-Schmidt)**: Contextually smoothed centroids `SemCtx` ($`\gamma_{\text{prev}} = 0.25,\; \gamma_{\text{next}} = 0.15`$, weight `1.4`) plus orthogonal residual $`q_\perp`$ against the top-2 anchors to bridge up to `10` multi-hop / paraphrased blocks
   - **Channel C (Quest Attention Upper Bound)**: Final Global layer Quest bound (weight `0.8`)
   - **Channel D (Episode / Topic-Direction Gist)**: Centroid, tail, trajectory, stem, and date alignment from `EpisodeGistBank` (weight `1.3`)
   - Applies EMA Per-Turn Continuity for follow-ups and anaphoric queries.
2. **Deduplication, Adaptive Safe Soft-ID & 2-Bit Belief Filtering**:
   - Retains the finest tier (`Tier-D > Tier-R > Tier-M > Tier-L`) per logical page to prevent double-counting.
   - Applies Soft-ID penalties for mismatched structured codes, entities, or speakers; down-weights `Superseded` blocks; excludes `Revoked` blocks completely.
3. **Always-ON Dual Abstention Gate**:
   - **Relevance Floor**: Abstains when absolute evidence falls below $`\tau_{\text{rel}} = 0.18`$ with zero rare-identifier overlap.
   - **Counterfactual Swap Margin $`\Lambda_{\text{swap}}`$**: Substitutes query entities/speakers with candidate-side alternatives; if the counterfactual score $`S_{\text{alt}}^*`$ comes within margin, abstains to prevent cross-entity/cross-speaker hallucination.
4. **Score-Variance Adaptive Slot Budgeting + Temporal-Spread MMR**:
   - **Peaked** (single-needle / exact fact: $`\Delta_5 \ge 0.18`$ and top confidence $`\ge 0.45`$): focuses on `K_blk = 8` (`128` slots) with `±1` local neighbor padding.
   - **Flat-Hybrid** (multi-hop / summarization / dialogue): allocates `K_blk = 24` (`384` slots) via temporal-spread MMR ($`\eta_{\text{time}} = 0.35`$).
5. **Span-Aware Contiguous-Run FP32 RoPE Rephasing**:
   - For recalled spans farther than `rephase_recall_beyond` (default `16,384`; disabled on NoPE models), preserves intra-run relative offsets while rotating contiguous runs in FP32 immediately ahead of the working window.

![Dual Abstention Gate & 2-Bit Revocation (Animated)](docs/assets/anim_05_abstention_gate.svg)

---

## 4. Fixed Memory Budgets (Strict O(1) as T → ∞)

Persistent memory ceilings under the `O1-Std` profile ($`P = 16,\; N_{\text{tot}} = 2{,}048,\; V_{\text{dict}} = 16{,}384,\; N_{\text{ep}} = 256`$). Growth across $`T = 64\text{K} \to 1\text{M} \to 1\text{B}`$ is strictly **`0 B`** (`O1-Lite` halves the Host pyramid).

| Model | $`L_g / H_{kv} / D_h / D`$ | Fixed GPU VRAM (KV + Shared Mask) | Fixed Host RAM (`O1-Std`) | Full-KV O(T) (@1M Ref.) |
| :--- | :--- | :---: | :---: | :---: |
| **`Qwen2.5-1.5B`** | `28 / 2 / 128 / 1536` | `48.0 MiB` | `548.0 MiB` | ~28 GiB |
| **`Qwen2.5-3B-Instruct`** | `36 / 2 / 128 / 2048` | `61.9 MiB` | `704.2 MiB` | ~36 GiB |
| **`Qwen3.5-4B`** *(Hybrid)* | `8 / 4 / 256 / 2560` | `55.6 MiB` | `~605 MiB` | ~20 GiB |
| **`Muse-Glimmer-1.5-30B-INT4`** *(Hybrid NoPE)* | `13 / 2 / 128 / 6656` | `101.2 MiB` | `301.5 MiB` | ~13 GiB *(Global BF16)* |

> See [`docs/technical_report.md`](docs/technical_report.md) for measurement protocols and full per-buffer breakdowns (Host RAM includes INT8 KV, fp16 scales, Quest indices, staging buffers, semantic centroids, bounded dictionary, and episode gist bank).

![Strict Total-O(1) VRAM Across 4K to 1M Tokens (Animated)](docs/assets/anim_06_flat_o1_1m.svg)

---

## 5. Standalone `<model>-noesis-halo` Bundles & SafeTensors Spec

Implementation: [`bundle.py`](o1_engram_retrofit/bundle.py), [`episode_gist.py`](o1_engram_retrofit/cache/episode_gist.py)

Retrofitting any Hugging Face model produces a self-contained `<model-name>-noesis-halo/` directory with 0-bit unchanged base weights. `NeuralTopicGistEncoder` integrates natively into SafeTensors under the `noesis_halo_gist.*` namespace and `__metadata__["noesis_halo_gist_config"]`.

### Stored Tensors (`noesis_halo_gist.*`)
- `noesis_halo_gist.mu_bg` `[D]`
- `noesis_halo_gist.whiten_proj.weight` `[d_gist, D]`
- `noesis_halo_gist.res_a.weight` `[d_mid, D]`
- `noesis_halo_gist.res_b.weight` `[d_gist, d_mid]`
- `noesis_halo_gist.logit_scale` `[]`

### Three SafeTensors Packaging Modes (`--gist-safetensors-mode`)
1. **`embedded` (default)**:
   - Single-file `model.safetensors`: atomically merges via temporary file + `os.replace` (never mutates upstream HF cache hardlinks, and verifies 0-bit SHA-256 across all base tensors post-merge).
   - Sharded models (e.g., 30B): leaves existing weight shards untouched and registers `noesis_halo_gist.safetensors` inside `model.safetensors.index.json`.
   - Reference-only bundles (`--backbone-mode reference`): automatically falls back to `noesis_halo.safetensors`.
2. **`unified`**: saves into `noesis_halo.safetensors`.
3. **`standalone`**: saves into `noesis_halo_gist.safetensors`.

### O(1) Auto-Load Priority (`load_gist_from_bundle_dir`)
Uses `safe_open` header indexing to seek and load only the 4–5 gist tensors in O(1) without touching large base weights:
1. `model.safetensors.index.json`
2. Single `model.safetensors`
3. Unified `noesis_halo.safetensors`
4. Standalone `noesis_halo_gist.safetensors`

---

## 6. Native C++17 Core (`cpp/` & `llama.cpp-noesis`)

A zero-dependency C++17 core matching the Python implementation's math and hard invariants is included in [`cpp/include/llama-noesis-halo.h`](cpp/include/llama-noesis-halo.h), [`cpp/src/llama-noesis-halo.cpp`](cpp/src/llama-noesis-halo.cpp), and [`cpp/tests/test-noesis-halo.cpp`](cpp/tests/test-noesis-halo.cpp), and is integrated into [`Altena-Works/llama.cpp-noesis`](https://github.com/Altena-Works/llama.cpp-noesis) (**enabled by default** via `--noesis-halo`; pass `--no-noesis-halo` to disable; not required if you only run Python / PyTorch inference).

- **Components**: `HostPyramidKV` (`R/M/L/XL (64×)/D` + Phase-Aligned FP64 Cody-Waite RoPE Coarsening + $`+\log m_r`$ mask injection), 8-Way `BoundedIdentifierDict`, `EpisodeGistBank`, W-TinyLFU priority decay (`P0/P1/P2/P3`), GPU KV Epoch Rebase coordinate translation, 6-step Adaptive Per-Turn TBCR router, and irreversible `llama_noesis_halo_revoke()`.
- **Zero-Dependency O(1) SafeTensors Seek Loader**:
  - `llama_noesis_halo_load_gist_safetensors(ctx, path)` reads `model.safetensors`, `model.safetensors.index.json`, `noesis_halo.safetensors`, or `noesis_halo_gist.safetensors` (`F32` / `F16` / `BF16`, prefixed or unprefixed) directly via header seek.
  - Measured on real `2,946.4 MiB` `Qwen2.5-1.5B` `model.safetensors`: **`1.07 ms`** load time, **`3.28e-7`** max absolute Python↔C++ projection error (`Qwen2.5-3B`: `1.36 ms`, `3.13e-7`).
  - Compiles cleanly under `-O2 -Wall -Wextra -Werror` with all **8/8 native invariant tests passing** (`0 B` Host growth up to `500M` tokens, FP64 RoPE `500M` & `2.5B` round-trip `< 1e-4`, chunk invariance, zero-entity episode recall, SafeTensors parity).

```bash
# Unit + 500M horizon invariant suite (8/8 PASS)
g++ -std=c++17 -O2 -Wall -Wextra -Werror \
  -Icpp/include cpp/src/llama-noesis-halo.cpp cpp/tests/test-noesis-halo.cpp \
  -o test-noesis-halo && ./test-noesis-halo

# Exhaustive 31,250,000-page (500,000,000 actual tokens, zero skip) stress benchmark
g++ -std=c++17 -O2 -Icpp/include \
  cpp/src/llama-noesis-halo.cpp cpp/tests/stress-noesis-halo-500m.cpp \
  -o stress-noesis-halo-500m && ./stress-noesis-halo-500m
```

---

## 7. Quickstart & CLI

### Installation
```bash
git clone https://github.com/Altena-Works/Noesis-Halo.git
cd Noesis-Halo
pip install -e .
```
Requirements: `python>=3.10`, `torch>=2.5`, `transformers>=5.0`, `numpy>=1.24`, `safetensors>=0.4`

### CLI Commands (`noesis-halo` / `o1-retrofit`)
Implementation: [`cli.py`](o1_engram_retrofit/cli.py), [`auto.py`](o1_engram_retrofit/auto.py)

```bash
# 1. Inspect model architecture automatically (zero weight edits; supports --config-only)
noesis-halo inspect --model Qwen/Qwen2.5-3B-Instruct --config-only

# 2. One-shot retrofit (Strict Total-O(1) + WikiText-2 NeuralTopicGistEncoder + SafeTensors merge)
noesis-halo auto \
  --model Qwen/Qwen2.5-1.5B \
  --mode strict-o1 \
  --o1-profile O1-Std \
  --recall-slots 512 \
  --gist-safetensors-mode embedded

# 3. Retrofit NeuralTopicGistEncoder into an existing <model>-noesis-halo bundle
noesis-halo integrate-gist \
  --model-dir models/Qwen2.5-1.5B-noesis-halo \
  --gist-safetensors-mode embedded \
  --upgrade-strict-o1

# 4. Audit O(1) GPU VRAM and state invariants
noesis-halo audit --model-dir models/Qwen2.5-1.5B-noesis-halo
```

Standalone integration script (supports 30B INT4 OOC), optional native C++17 / CUDA / Rust acceleration build, and unit tests:
```bash
# Optional: compile native C++17 core, CUDA/CPU fused kernels, and Rust hot-path ops (auto-detected by PyTorch runtime)
python scripts/build_native.py
python scripts/test_native_backends.py

python scripts/test_tbcr_unit.py
python scripts/integrate_noesis_halo_gist.py --model Qwen/Qwen2.5-1.5B --gist-safetensors-mode embedded
```

### Python API
```python
from o1_engram_retrofit import load_noesis_halo_model

# Auto-detects NeuralTopicGistEncoder from SafeTensors and attaches StrictO1Runtime
model, tokenizer, profile, runtime = load_noesis_halo_model(
    "4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2",  # or a local <model>-noesis-halo bundle
    device="cuda:0",
)
# Streaming inference (O(1) GPU VRAM / O(1) Host RAM / 0 B Disk)
logits, _ = runtime.stream_forward(input_ids, chunk_size=32)
runtime.reset()
```

---

## 8. Repository Layout

```text
Noesis-Halo/
├── README.md                            # English README (this file)
├── README_ja.md                         # Japanese README
├── LICENSE                              # MIT License
├── NOTICE                               # Third-party model & ecosystem notices
├── pyproject.toml                       # Python package metadata (MIT)
├── o1_retrofit.py                       # CLI entrypoint wrapper
├── cpp/
│   ├── CMakeLists.txt                   # Shared library (`noesis_halo_core`) & C++ test build
│   ├── include/llama-noesis-halo.h      # Zero-dependency C++17 public header
│   ├── src/llama-noesis-halo.cpp        # C++17 Total-O(1) core + SafeTensors O(1) seek loader
│   ├── kernels/                         # Fused CPU/CUDA PyTorch kernels (Q4/INT8 dequant, SO(8) scan, Causal EMA)
│   └── tests/
│       ├── test-noesis-halo.cpp          # C++17 8-suite invariant, FP64 RoPE & 500M horizon tests
│       ├── stress-noesis-halo-500m.cpp   # Exhaustive 31,250,000-page (500M actual tokens) stress test
│       └── bench-noesis-halo-latency.cpp # C++17 4K->1M latency microbenchmark
├── rust/
│   └── noesis_halo_rust/                # Pure-std Rust cdylib (4-way Engram suffix, FP64 Sparse KKT, 1D Ward, BoundedDict)
├── docs/
│   ├── technical_report.md              # Technical report (full results & Q&A, EN)
│   ├── technical_report_ja.md           # Technical report (full results & Q&A, JA)
│   ├── strict_o1_total_memory_spec.md   # Strict Total-O(1) specification
│   └── assets/                          # Architecture, executive summary & benchmark figures (SVG + 2x PNG)
├── o1_engram_retrofit/
│   ├── cli.py                           # Unified CLI (`inspect`, `auto`, `integrate-gist`, `audit`)
│   ├── auto.py                          # One-shot retrofit (`auto_retrofit_strict_o1` / `auto_retrofit`)
│   ├── bundle.py                        # `<model>-noesis-halo` I/O, SafeTensors merge & `StrictO1Runtime`
│   ├── discovery.py                     # Automatic HF architecture discovery (SWA/NoPE/Softcap/GQA)
│   ├── profile.py / calibration.py / guards.py
│   ├── quantized_ooc.py / ooc_streaming.py  # 30B INT4 layer-wise OOC streaming & 70%-depth feature capture
│   ├── hybrid_ooc.py / runtime.py       # 0-bit BF16 Hybrid OOC loader & unified runtime
│   ├── cache/
│   │   ├── pyramid_kv.py                # Tier-1 HostPyramidKV (R/M/L/D, Phase-Aligned RoPE, KIVI INT8)
│   │   ├── bounded_dict.py              # Tier-2 8-Way 6+1 Typed BoundedIdentifierDict + 2-bit belief states
│   │   ├── episode_gist.py              # Tier-2.5 EpisodeGistBank + NeuralTopicGistEncoder + SafeTensors API
│   │   ├── tbcr_o1_controller.py        # Tier-0/3 StrictO1PyramidLayer + TBCRStrictO1Controller
│   │   ├── thinking_guard.py            # Harmony Thinking-Model intra-turn isolation & end-of-turn purge
│   │   ├── tiered_kv.py                 # Reference O(T) Host RAM baseline
│   │   └── sink_window.py / masks.py / positions.py / streaming.py
│   ├── training/
│   │   ├── gist_trainer.py              # General-text (WikiText-2) NeuralTopicGistEncoder trainer
│   │   └── trainer.py / losses.py / teacher_cache.py  # Optional Sidecar trainer
│   ├── engram/
│   │   ├── online_evicted.py            # Strictly bounded Suffix Engram (capped `max_cands`)
│   │   └── scoped_key.py / sparse_kkt.py / revision.py / storage.py / tokenizer_bridge.py
│   ├── sidecar/                         # Optional residual Sidecar modules
│   └── evaluation/                      # PPL / Recall / VRAM audit utilities
└── scripts/
    ├── test_tbcr_unit.py                # Strict Total-O(1) v2 core unit tests (15/15 PASS)
    ├── eval_500m_comparison.py          # 4K->500M Full-KV OOM, FP32 vs FP64 RoPE & native C++17 probe
    ├── eval_chat_lane_multisuite.py     # Symmetric Chat Template multi-suite evaluation
    ├── eval_ood_64k_recall_and_adv.py   # 64K OOD recall & adversarial abstention audit
    ├── eval_v2_progressive_scaling.py   # 6+1 typed dictionary 0.5B–4B 6-model scaling audit
    ├── integrate_noesis_halo_gist.py    # Gist training, SafeTensors merge & round-trip verification CLI
    ├── train_and_eval_tbcr_gist.py      # Layer-isolated multi-suite eval (Dev / Holdout / LongMemEval-S / LoCoMo)
    ├── verify_gate5_strict_o1.py        # 1M invariants, WikiText-2 PPL & long-context recall runner
    ├── verify_gate5_dialogue_100mib.py  # 42.2K 6-turn continuous dialogue & long temporal QA audit
    ├── verify_gate5_3_muse_glimmer_30b.py # 30B INT4 real-weights audit & OOC Gist integration
    ├── verify_llm_jp_42_8b_thinking_v2.py # 8B Thinking model (Harmony ThinkingGuard) verification
    ├── plot_summary_overview_v2.py      # Single-page executive summary figure generator
    ├── build_readme_animated_svgs.py    # 6 GitHub-native technical animated SVG generator
    ├── plot_architecture_v2.py          # Architecture diagram generator
    ├── plot_muse_glimmer_30b_benchmark.py # 30B INT4 v2 benchmark comparison figure generator
    ├── plot_v2_vs_v1_baseline.py        # Baseline / v1 / v2 comprehensive comparison figure generator
    └── plot_v2_progressive_scaling.py   # 0.5B–4B 6-model scaling figure generator
```

---

## 9. Verification Summary (Standard LLM / v1 / v2)

All evaluations below were measured on a single 16 GB GPU (RTX 5070 Ti), directly comparing **Noesis-Halo v2** (single locked configuration `W=1024, S=4, K=512`, abstention gate always ON) against **standard LLMs (`Full-KV` O(T) / `Sliding Window K=0`) and v1**.

![Noesis-Halo Baseline / v1 / v2 Comprehensive Comparison](docs/assets/comparison_baseline_v1_v2.png)

![Noesis-Halo v2 0.5B-4B Progressive Scaling](docs/assets/v2_progressive_scaling_6plus1.png)

![Muse-Glimmer-1.5-30B-INT4 Standard vs. Noesis-Halo v2 Benchmark](docs/assets/benchmark_muse_glimmer_30b_comparison.png)

![Noesis-Halo v2 500M Horizon & FP64 RoPE Verification](docs/assets/summary_noesis_halo_v2_500m_performance.png)

> **Selective O(1) Retention Note**: Fixed `61.9 MiB` / `101.2 MiB` GPU KV across `500M` tokens is **selective O(1) retention + hierarchical coarsening, NOT lossless uniform compression of all 500M tokens** (which is information-theoretically impossible at `< 1 B/tok`). High-priority directives, identifiers, and latest revisions are pinned verbatim in `Tier-D` at full KV fidelity, while transient filler and background prose are actively pruned (`P3` noise pruning) or coarsened through `Tier-M/L/XL` rings.

### Verified Results (Noesis-Halo v2)

| Verification Suite | Verdict | Key Measured Results (v2 vs. v1 / Baseline) |
| :--- | :---: | :--- |
| **1M Memory & Math Invariants** | **ALL PASS** | `4K → 1M` GPU/Host/Disk growth **`0 B`**, 64K→1M RSS delta **`+0.65 MiB`**, routing latency ratio `1M/64K = 1.040×` (`1M/512K = 1.111×`), $`+\log m_r`$ attention error `1.43e-6` (Softcap `1.55e-6`), `C=1/16/32` bit-exact, RoPE phase alignment `1.000 vs 0.845`, short-context / zero-lookahead / backbone `0-bit` unchanged, Revoked leak `0%` |
| **WikiText-2 PPL & Forced 4× Compression** | **3B PASS / Order Restored** | `Qwen2.5-3B` (GPU `61.9M` / Host `704.2M`): `T=2048` **`-0.081%`**, `T=4096` **`+0.045%`** (`v1 +0.050%`), Forced 4× **`+0.611%`** `< Naive +0.636%` << `Sliding Window +3.449%` (`-82.3%` error). `Qwen2.5-1.5B` (GPU `48.0M` / Host `548.0M`): `T=2048` **`-0.013%`**, `T=4096` `+0.113%` (`late +0.053%`), Forced 4× **`+0.450%`** `< Naive +0.460%` << `Sliding Window +3.117%` (`-85.6%` error; resolves v1 inversion) |
| **64K Long-Context Recall & Abstention (`Qwen2.5-3B-Instruct`)** | **10/11 at 100%** | `Recall@512` **`100%`**, `NL Prose 64K Recall` **`100%`** (`Full-KV 40%`, `v1 80%`), `NL Implicit Revision` **`100%`** (`Full-KV 0%`, `v1 50%`, stale leak `0%`), **`NL Adversarial Abstain 100%`** (`Full-KV 100%`, `v1 0%`), `NL Adversarial No-Leak 100%` (`Full-KV 75%`, `v1 25%`), `Code Adversarial Abstain 100%` (`Full-KV 100%`), `Code 64K Gen 80%` (`Full-KV 60%`, `v1 60%`) — at `61.9 MiB` GPU KV (`37.2×` smaller than `Full-KV 2,304 MiB`) |
| **0.5B–4B 6-Model Progressive Scaling (16K + 100-Page Flood)** | **47/48 (97.9%) > Full-KV** | Across `Qwen2.5-0.5B / Qwen3.5-0.8B / Qwen2.5-1.5B / LFM3-1.7B / Qwen2.5-3B-Instruct / Qwen3.5-4B`: **v2 `47/48 (97.9%)`** (`100%` on 5/6 models, adversarial safety **`12/12 = 100%`**) vs. `Full-KV O(T)` `39/48 (81.2%)` (`9/12` adversarial leaks) and `Sliding Window` `16.7%` positive recall |
| **42.2K 6-Turn Continuous Dialogue & Temporal QA (`Qwen2.5-3B-Instruct`)** | **ALL PASS** | **42.2K 6-Turn Dialogue**: **`6/6 PASS`** at **`61.9 MiB`** GPU KV (`23.9×` smaller than Full-KV `1,482.8 MiB`, `Δ=0 B`; resolves v1 Turn-1 over-abstention `5/6 → 6/6`). **Long Temporal QA (`>100 MiB, n=16`)**: **`12.50%`** (**2×** v1 `6.25%` / Sliding Window `6.25%`, `0` false abstentions) |
| **Long-Dialogue QA Benchmarks (`Qwen2.5-3B-Instruct`)** | **Broad Gains** | **LongMemEval (Dev)**: `81.25%` Bidir / `78.12%` Strict (`> Full-KV 78.12% / 75.00%`); **LongMemEval (Holdout)**: **`90.62%` (`29/32`)** (`+3.1 pp` vs. v1 `87.5%`, Sliding Window `25.0%`); **LongMemEval-S**: **`50.0%` (`F1 0.4268`)** (`> Full-KV 16.67% bidir / 0.0% strict, F1 0.2209`); **LoCoMo**: **`18.0%`** (`+6.0 pp` vs. v1 `12.0%`, `F1 0.2476 > Full-KV 0.2256`). Zero false abstentions across all `64` LongMemEval queries |
| **`Muse-Glimmer-1.5-30B-INT4` v2 Full Verification** | **ALL PASS** | All hard invariants PASS (`0-bit` short-context, zero-lookahead, 3 INT4 shards SHA-256 exact, peak VRAM `12.53 GiB`, GPU/Host growth `0 B`). WikiText-2 PPL: `T=2048` **`-0.011%`** (`Chunk=8`) / **`+0.003%`** (`Chunk=4`), `T=4096` **`+0.028%`** (`Top-1 98.71%`), Forced 4× **`+0.483%`** vs. `Sliding Window +2.332%` (`-79%` error). **64K Streaming Recall (Topic Gist ON, `8.21 MiB` integrated): `14/14 (100%) PASS`** (`213.7 tok/s`, GPU `101.2M` / Host `301.5M`, `Δ=0 B`) |
| **CPU Unit Tests & C++17 Parity** | **15/15 + 8/8 PASS** | `scripts/test_tbcr_unit.py` 15/15 suites PASS (including 6+1 Soft Floor, counterfactual swap, non-overlapping coarsening). Native C++17 `test-noesis-halo` 8/8 PASS; SafeTensors load `1.07 / 1.36 ms`, Py↔C++ max abs error `3.28e-7 / 3.13e-7` |
| **500M Exhaustive Horizon & GPU KV Epoch Rebase (`llama.cpp-noesis`)** | **ALL PASS** | **Exhaustive 500M (`stress-noesis-halo-500m`)**: `31,250,000` consecutive pages (`500,000,000` actual tokens, zero skip) ingested at `0.967 Mtok/s`, **`Δ0 B` host growth** (`13.09 MiB` OS RSS), `1,907` W-TinyLFU halving epochs, `953.7` `Tier-XL` wraps, **`18/18 PASS`** (`P0 4/4`, `P1 4/4`, `Revision 2/2`, `Adv Abstain 6/6`, `Revocation 2/2`). **FP64 Cody-Waite RoPE** (CPU & CUDA): eliminates FP32 phase collapse (`32/32` unique positions @ 500M vs. FP32 `2/32`). **Live 30B `Q4_K` GPU KV Epoch Rebase** (RTX 4080): 3 consecutive rebases (`delta=3248 → 6704 → 9856`) across multi-turn prefix reuse with **`Δ0 MiB` VRAM** (`15,274 MiB` constant) |

### Open Boundaries
- **Multi-session aggregation & temporal reasoning (`LoCoMo 18.0%` vs. `Full-KV 24.0%`, long temporal QA `12.5%`)**: Substantially improved over v1—surpassing Full-KV on LoCoMo F1 (`0.2476` vs. `0.2256`)—while exact-match multi-session aggregation still has headroom.
- **`Qwen2.5-1.5B` `T=4096` PPL (`+0.113%`, `late +0.053%`) and `64K Code Recall (Gen)` (`80%`, `Recall@512 = 100%`)**: Retrieval already reaches 100%; the remaining minor gap reflects the 3B/1.5B base models' own long-context generation robustness.

---

## 10. Theoretical Limits & Known Constraints

1. **Information-Theoretic Capacity Bound (Pigeonhole Principle)**: Because memory is strictly Total-O(1), injecting far more than `N_D = 256` independent random identifiers within a single stream will eventually evict lower-priority entries from `Tier-D` (`Tier-L` verbatim anchors serve as a second line of defense, and the Dual Abstention Gate prevents fabrication when recall is unavailable).
2. **Distant Background Surface-Form Blurring**: Background slots in `Tier-M` (`4×`) and `Tier-L` (`16×`) are merged into phase-aligned prototypes, gradually softening verbatim phrasing for non-salient background text while preserving semantics and attention denominator balance via Phase-Aligned RoPE + $`\log m_r`$.
3. **Backbone Specificity of `NeuralTopicGistEncoder`**: The optional gist projection is tied to each backbone's 70%-depth hidden space and cannot be transplanted across different models directly (however, closed-form whitening + lightweight residual training on general WikiText-2 text takes only a few seconds).

---

## Citation

```bibtex
@software{altenaworks2026noesishalo,
  title   = {Noesis-Halo: Strict Total-O(1) KV-Cache and Hierarchical Memory Architecture for Frozen Pretrained LLMs},
  author  = {Altena Works},
  year    = {2026},
  url     = {https://github.com/Altena-Works/Noesis-Halo}
}
```

---

## License

**MIT License (`MIT`)** — `SPDX-License-Identifier: MIT`.

- Copyright (c) 2026-2027 Altena Works. Full verbatim terms in [`LICENSE`](LICENSE); third-party model and ecosystem notices in [`NOTICE`](NOTICE).
- Retrofitted third-party pretrained checkpoints (such as [`4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2`](https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-INT4-noesis-halo-v2)) preserve all upstream backbone licenses intact.
