---
license: apache-2.0
language:
  - en
pipeline_tag: image-text-to-text
base_model: meta-models/Muse-Glimmer-1.5-30B-NVFP4
tags:
  - muse-glimmer
  - multimodal
  - image-text-to-text
  - pruned
  - nvfp4
  - modelopt
  - backprop-free
  - vllm
---

# Muse-Glimmer-1.5-24B-Pruned-NVFP4 (Multimodal, Backprop-Free Restored)

A **structured-pruned and backprop-free restored multimodal** derivative of [`meta-models/Muse-Glimmer-1.5-30B-NVFP4`](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-NVFP4) with the **original ViT-G/14 perception encoder 100% intact (bit-for-bit untouched)**, engineered to fit on a **single 24 GB GPU** (with BF16 embeddings for out-of-the-box `vLLM` compatibility).

> Looking for the even smaller **text-only** variant (`22.01B`, `14.73 GB`, maximum KV-cache headroom on shared 24 GB GPUs)? See [`mkurman/muse-glimmer-1.5-pruned-14336-text-only`](https://huggingface.co/mkurman/muse-glimmer-1.5-pruned-14336-text-only).

## Key Highlights

- **Full Vision Intact + 21.0% Smaller LLM (`29.6B → 23.93B` total):** Structured MLP width pruning across all 52 language decoder layers (`19,968 → 14,336`, `-28.2%` FFN width / `-5.85B` LLM parameters) while keeping the full ~1.9B ViT-G/14 perception encoder, vision adapter, and vision projection **100% untouched** for native image and video understanding.
- **vLLM-Ready ModelOpt Mixed-Precision NVFP4 (`16.46 GB`):** Fits on a dedicated 24 GB GPU (and supports `--language-model-only` in `vLLM` to drop VRAM usage to `~14.3 GiB` whenever vision isn't needed).
- **Zero-Backprop Quality Restoration in `11.5 Seconds`:** After pruning, language accuracy was restored using a **single-pass, completely backpropagation-free** method (no gradient descent, no optimizer states, no LoRA/SFT training loop):
  - **Method compute time (single pass):** **`11.5s`** on a single RTX 3090 Ti (`30.4s` total end-to-end including checkpoint export)
  - **Knowledge-4:** `+0.92%` recovery over the raw prune (`92.2%` of unpruned baseline), with **GPQA-Diamond reaching `34.85%` (`+1.52%` above the unpruned 30B model)**
  - **Instruction Following (IFEval-64):** **`+4.69%` prompt strict** (`62.50% → 67.19%`) and **`+4.90%` instruction strict** (`70.59% → 75.49%`)
  - **Long-Context & Native Tool-Calling:** **100% preserved** on LongBench-v2 (`<=28K` context) and BFCL native `<atem:invoke>` tool calling (`81.25%` AST / `100.0%` abstention)

---

## Model Specifications

| Property | Unpruned (`Muse-Glimmer-1.5-30B-NVFP4`) | **This Model (Pruned + Restored, Multimodal)** |
| --- | --- | --- |
| **Total Parameters** | ~29.6B *(27.85B text + ~1.9B vision)* | **23.93B** *(22.01B text + ~1.9B untouched vision, `-19.2%` total)* |
| **Checkpoint Size on Disk** | `17.40 GB` | **`16.46 GB`** *(5 shards; vision encoder intact in shard 5)* |
| **Layers / Hidden Dim** | 52 / 6,656 | 52 / 6,656 |
| **Attention Pattern** | `[Local (SWA-2048) × 3, Global NoPE] × 13`, GQA 32Q / 2KV | Unchanged (100% preserved) |
| **FFN Intermediate Dim (SwiGLU)** | 19,968 | **14,336** (`-28.2%`) |
| **Perception Encoder** | ViT-G/14 (50 layers, width 1536, patch 14) | **100% intact (bit-for-bit identical to upstream)** |
| **Modalities** | Input: Text + Image + Video, Output: Text | **Input: Text + Image + Video, Output: Text** |
| **Precision Format** | ModelOpt NVFP4 (incl. NVFP4 embeddings) | ModelOpt Mixed-Precision NVFP4 (BF16 embeddings, vLLM-ready) |
| **Restoration Method** | — | **Backprop-free single pass (`11.5s` solve / `30.4s` end-to-end, 1× RTX 3090 Ti)** |
| **License** | Apache 2.0 | Apache 2.0 |

---

## Benchmark Results

All text/reasoning/agentic evaluations below share identical language backbone weights with the text-only release (vision weights live exclusively in the untouched perception encoder).

### 1. Knowledge & Reasoning (`Knowledge-4` Held-Out Suite — Direct Answer)

Evaluated across the exact same **1,056 held-out questions** (`MMLU` 285 across all 57 subjects, `ARC-Challenge` 293, `MMLU-Pro` 280 across all 14 categories, `GPQA-Diamond` 198) using the native `to=user<|message|>` direct-answer prompt format.

| Benchmark | Unpruned `30B-NVFP4`<br>(`17.40 GB`) | Pruned<br>(`inter=14336`) | **Pruned + Backprop-Free (`11.5s`)**<br>(`16.46 GB` VL / `14.73 GB` text) | Retention vs. Unpruned | Recovery vs. Pruned |
| --- | ---: | ---: | ---: | ---: | ---: |
| **MMLU** *(285)* | 71.93% | 68.07% | **68.42%** | 95.1% | `+0.35%` |
| **ARC-Challenge** *(293)* | 87.03% | 78.50% | **79.52%** | 91.4% | `+1.02%` |
| **MMLU-Pro** *(280)* | 47.50% | **38.93%** | 38.21% | 80.4% | `-0.72%` |
| **GPQA-Diamond** *(198)* | 33.33% | 31.82% | **34.85%** | **104.6%** | **`+3.03%`** |
| **Knowledge-4 Macro Avg** | **59.95%** | 54.33% | **55.25%** | **92.2%** | **`+0.92%`** |

### 2. Instruction Following, Long Context, Tool Calling & Reasoning (`vLLM`, 1× RTX 3090 Ti)

Evaluated end-to-end in **`vLLM 0.35.0`** (`max_model_len=32768`, `kv_cache_dtype="fp8"`, greedy decoding `temperature=0.0`). *(The unpruned `17.40 GB` NVFP4 checkpoint cannot be loaded directly in `vLLM 0.35.0` on a single 24 GB GPU due to VRAM limits and NVFP4-packed embeddings; its Knowledge-4 scores above were measured via exact layer-by-layer streaming.)*

| Benchmark | Pruned<br>(`inter=14336`) | **Pruned + Backprop-Free (`11.5s`)** | Delta |
| --- | ---: | ---: | ---: |
| **IFEval-64** *(Prompt Strict)* | 62.50% *(40/64)* | **67.19%** *(43/64)* | **`+4.69%`** |
| **IFEval-64** *(Instruction Strict)* | 70.59% *(72/102)* | **75.49%** *(77/102)* | **`+4.90%`** |
| **LongBench-v2** *(24 short, `<=28K` ctx)* | 37.50% *(9/24, 23 parsed)* | **37.50%** *(9/24, 23 parsed)* | `0.00%` *(100% preserved)* |
| **BFCL-24 Native Tool Call** *(`<atem:invoke>` AST)* | 81.25% *(13/16)* | **81.25%** *(13/16)* | `0.00%` *(100% preserved)* |
| **BFCL-24 Irrelevance Abstention** | 100.00% *(8/8)* | **100.00%** *(8/8)* | `0.00%` *(100% preserved)* |
| **ARC-AGI v1** *(24 eval, greedy 1-try `low`)* | **37.50%** *(9/24, 18 parsed)* | 25.00% *(6/24, 18 parsed)* | `-12.50%` |

---

## Serving with `vLLM`

### Multimodal (Text + Image + Video)

```bash
vllm serve mkurman/muse-glimmer-1.5-pruned-14336 \
  --max-model-len 32768 \
  --kv-cache-dtype fp8 \
  --gpu-memory-utilization 0.90 \
  --enforce-eager
```

### Text-Only Mode (Lower VRAM, Skips Loading Vision Encoder)

```bash
vllm serve mkurman/muse-glimmer-1.5-pruned-14336 \
  --language-model-only \
  --max-model-len 32768 \
  --kv-cache-dtype fp8 \
  --gpu-memory-utilization 0.85 \
  --enforce-eager
```

### Recommended Generation Settings

Following the upstream Muse Glimmer 1.5 recommendations:
- `temperature = 1.0`, `top_p = 0.95`, `top_k = 64`
- Control thinking budget via `chat_template_kwargs={"reasoning_effort": "low" | "medium" | "high" | "xhigh"}` (default: `xhigh`; use `low` for fast responses or `high`/`xhigh` for complex coding and agentic tasks).

---

## Limitations & Safety

- **Pruning & Post-Processing Trade-offs:** Structured MLP width pruning and fast backprop-free recovery retain strong knowledge, instruction-following, long-context, and tool-calling performance (with the vision encoder untouched), while introducing some expected gap on dense-knowledge recall (`MMLU-Pro`) and greedy single-try visual grid puzzles (`ARC-AGI v1`) relative to the unpruned 30B model. Multimodal VQA benchmarks were not re-scored separately on this release.
- **Safety:** Derived from `meta-models/Muse-Glimmer-1.5-30B-NVFP4` under the **Apache 2.0** license. Weight pruning and post-processing can alter upstream safety and refusal characteristics; evaluate appropriately before production deployment.

## Acknowledgements

Built on top of [`meta-models/Muse-Glimmer-1.5-30B-NVFP4`](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-NVFP4) by Meta Superintelligence Labs.
