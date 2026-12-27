---
license: apache-2.0
base_model: thinkingmachines/Inkling-2-Mini
pipeline_tag: image-text-to-text
library_name: transformers
language:
  - en
  - multilingual
tags:
  - inkling2_loop
  - moe
  - multimodal
  - vision
  - pruned
  - expert-pruning
  - reap
  - nvfp4
  - mxfp8
  - reasoning
  - tool-use
  - vllm
---

# Inkling-2-Mini — 80/128 Experts REAP-Pruned (`17.21B`, Multimodal NVFP4/MXFP8)

A losslessly expert-pruned, **vision-retaining** checkpoint of [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) built with [`llama-pruning`](https://github.com/MedITSolutionsKurman/llama-pruning) using **REAP (Router-weighted Expert Activation Pruning)** and **direct safetensors slicing** — preserving the original native **NVFP4** (layers 0–19), **MXFP8** (layers 20–23), and the complete **23-layer vision encoder** (`318.3M` params, `422` tensors) with **zero dequantization/requantization loss**.

Shrinking the routed expert bank from `128 → 80` (`-37.5%` experts, retaining **93.42%** mean REAP energy) cuts checkpoint size from **`19.53 GB → 13.64 GB`** (`-5.88 GB` / `-30.1%`), fitting comfortably on a single 24 GB GPU (such as an RTX 3090 Ti / 4090, vs. the 32 GB+ VRAM recommended for the full model) while retaining full image + text multimodal capability.

> Looking for the smaller text-only variant (`13.01 GB`, vision tower stripped)? See [`mkurman/Inkling-2-Mini-llama-prune-38-text`](https://huggingface.co/mkurman/Inkling-2-Mini-llama-prune-38-text).

## Model Summary

| Metric | Original `Inkling-2-Mini` | This Model (`80e` REAP, multimodal) | Delta |
|---|---:|---:|---:|
| **Total Parameters** | `26.4B` | **`17.21B`** (`17,213,043,072`) | `-34.8%` |
| **Active Unique Params / Token** | `~3.4B` (top-8) | **`~3.4B`** (top-8) | unchanged |
| **Looped Architecture** | `24` physical (`6–17` ×3 = `48` logical) | **`24` physical (`6–17` ×3 = `48` logical)** | intact |
| **Routed Experts / Layer** | `128` | **`80`** | `-37.5%` |
| **Vision Tower (`model.visual.*`)** | 23-layer ViT (`318.3M` / `637 MB`) | **Fully retained (untouched)** | `0` dropped |
| **Checkpoint Size (NVFP4 + MXFP8)** | `19.53 GB` | **`13.64 GB`** | `-5.88 GB` (`-30.1%`) |
| **REAP Energy Retained (24 layers)** | `100.0%` | **`93.42%` mean** (`88.63%` min layer) | — |
| **Text MMLU-50 (reasoning, `max_tokens=1024`)** | — | **`91.9%`** (`34/37` completed; `68.0%` overall) | `336–354` agg tok/s |

## Pruning Methodology

1. **Balanced Looped-Core Calibration**: Ran `80 × 512 = 40,960` tokens uniformly shuffled across all categories of [`angrygiraffe/claude-opus-4.6-4.7-reasoning-8.7k`](https://huggingface.co/datasets/angrygiraffe/claude-opus-4.6-4.7-reasoning-8.7k) (coding, math, reasoning, English) through all 24 physical layers — accumulating **`122,880` effective token-passes** across the 3× looped middle layers (`6–17`) with `0.0` dead experts.
2. **REAP Expert Scoring**: Each expert $e$ in physical layer $\ell$ is scored by its total router-weighted residual contribution:
   $$\text{REAP}_{\ell, e} = \sum_{t:\, e \in \text{top-}8(t)} w_{\ell, e}(t) \cdot \|E_{\ell, e}(x_t)\|_2$$
   The top `80/128` experts per layer are retained (sorted ascending to preserve relative ordering).
3. **Lossless Native NVFP4 / MXFP8 Slicing**: `w13_weight`, `w2_weight`, per-expert block scales, per-expert `amax`, and router `gate.{weight,bias}` tensors are sliced directly along dimension `0` inside the original safetensors checkpoint (`184` tensors sliced), while `config.json` (`n_routed_experts: 80`), `hf_quant_config.json`, `processor_config.json`, and `model.safetensors.index.json` remain fully synchronized.
4. **Vision Encoder Preserved**: All `422` `model.visual.*` tensors and `vision_config` are left byte-identical to the original release.

## Serving with vLLM (`>= 0.35.0`)

Requires **vLLM `>= 0.35.0`** (with `Inkling2LoopForConditionalGeneration` and Humming NVFP4/MXFP8 kernels):

```bash
vllm serve mkurman/Inkling-2-Mini-llama-prune-38 \
  --served-model-name inkling-2-mini-80e-vl-pruned \
  --max-model-len 65536 \
  --max-num-seqs 16 \
  --kv-cache-dtype fp8 \
  --gpu-memory-utilization 0.94 \
  --enable-auto-tool-choice \
  --tool-call-parser inkling \
  --reasoning-parser inkling \
  --host 0.0.0.0 --port 8000
```

> **Tips:**
> - Omit `--language-model-only` to enable image + text inputs (or add `--language-model-only` anytime if you temporarily want extra KV cache for text-only sessions).
> - On 24 GB GPUs, `--kv-cache-dtype fp8` maximizes context length (`32k–64k`); on 32 GB+ GPUs you can drop it to use default BF16 KV cache.
> - Supports native Inkling reasoning (`--reasoning-parser inkling`) and automatic function/tool calling (`--enable-auto-tool-choice --tool-call-parser inkling`).

## Usage with Transformers (`>= 5.23.0`)

`transformers >= 5.23.0` loads `inkling2_loop` checkpoints natively (dequantizing NVFP4/MXFP8 experts to BF16 in memory):

```python
import torch
from transformers import AutoModelForImageTextToText, AutoProcessor

model_id = "mkurman/Inkling-2-Mini-llama-prune-38"
processor = AutoProcessor.from_pretrained(model_id)
model = AutoModelForImageTextToText.from_pretrained(
    model_id,
    dtype=torch.bfloat16,
    device_map="auto",
)
```

## Limitations & License

- **Calibration domain**: Routed experts were selected using text coding, math, reasoning, and English calibration data; while the entire vision encoder and multimodal projector are untouched, rare visual-domain experts in the text decoder were not separately calibrated on image-heavy datasets.
- **Zero-shot pruned**: No post-pruning fine-tuning was performed.
- **License & AUP**: Inherits the Apache 2.0 license and [Model Acceptable Use Policy](https://thinkingmachines.ai/model-acceptable-use-policy/) from [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini).
