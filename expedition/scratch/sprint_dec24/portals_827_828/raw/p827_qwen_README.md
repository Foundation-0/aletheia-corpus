---
license: apache-2.0
base_model: Qwen/Qwen3.5-4B
pipeline_tag: text-generation
library_name: transformers
language:
  - en
  - multilingual
tags:
  - qwen3_5
  - pruned
  - structured-pruning
  - ridge-reconstruction
  - swiglu
  - reasoning
  - tool-use
  - vllm
---

# Qwen3.5-4B — 20% MLP Pruned (`4.10B`, Zero-Shot)

A structurally width-pruned checkpoint of [`Qwen/Qwen3.5-4B`](https://huggingface.co/Qwen/Qwen3.5-4B) created with [`llama-pruning`](https://github.com/MedITSolutionsKurman/llama-pruning) using **activation-aware SwiGLU output saliency (`swiglu_output`) + sequential closed-form Ridge `down_proj` reconstruction** — **no fine-tuning or distillation required**.

All **32 decoder layers** (hybrid GatedDeltaNet linear attention + full attention) remain intact so long-context reasoning and tool-calling stability are preserved; only the MLP intermediate width is compressed from `9216 → 7424` (`-19.4%` MLP width, `-9.7%` total parameters).

## Model Summary

| Metric | Original `Qwen/Qwen3.5-4B` | This Model (`20%` MLP pruned) | Delta |
|---|---:|---:|---:|
| **Parameters** | `4.54B` | **`4.10B`** (`4,098,863,616`) | `-9.70%` |
| **Checkpoint Size (BF16)** | `~9.1 GB` | **`7.7 GB`** | `-1.4 GB` |
| **Layers × MLP Width** | `32L × 9216` | **`32L × 7424`** | `-19.44%` MLP |
| **Held-out PPL (512-tok, 14.4k toks)** | `7.11` | **`8.72`** | `+1.61` |
| **Forward KL vs. Original** | `0.0000` | **`0.2617`** | — |
| **Top-1 Token Agreement** | `100.0%` | **`79.10%`** | — |
| **Final-Layer Hidden Cosine** | `1.0000` | **`0.9354`** | — |
| **MMLU-200 (zero-shot)** | `71.00%` | **`67.00%`** | `94.4%` retained |

## Pruning Methodology

1. **Balanced Long-Context Calibration**: Calibrated on `64 × 1024 = 65,536` tokens uniformly shuffled across all categories of [`angrygiraffe/claude-opus-4.6-4.7-reasoning-8.7k`](https://huggingface.co/datasets/angrygiraffe/claude-opus-4.6-4.7-reasoning-8.7k) (coding, math, reasoning, general English).
2. **Exact Post-SiLU Output Saliency (`swiglu_output`)**: Each MLP neuron $k$ is scored by its true residual-stream contribution $\|z_k\|_2 \cdot \|W_{\text{down}}[:, k]\|_2$, where $z = \text{SiLU}(W_{\text{gate}} x) \odot (W_{\text{up}} x)$.
3. **Sequential Closed-Form Ridge Reconstruction (`damping=0.5`)**: Layers are pruned sequentially from layer `0` to `31` so downstream calibration sees the pruned upstream activations, and each surviving `down_proj` is updated via damped least-squares ($W_{\text{down}}' = W_{\text{down}} G_{:,S}(G_{S,S} + \lambda I)^{-1}$) to absorb output energy from pruned neurons.
4. **All 32 Attention / GDN Layers Preserved**: Keeping depth intact avoids long-context state drift on 25k–64k token agentic sessions.

## Serving with vLLM (64k Context + Tools + Reasoning)

Runs comfortably on a single 24 GB GPU (e.g., RTX 3090 Ti / 4090) with **336k+ KV cache tokens** (`5.13×` concurrency at 64k context):

```bash
vllm serve mkurman/Qwen3.5-4B-llama-prune-20 \
  --served-model-name qwen3.5-4b-20pct-pruned \
  --dtype bfloat16 \
  --max-model-len 65536 \
  --language-model-only \
  --gpu-memory-utilization 0.85 \
  --enable-auto-tool-choice \
  --tool-call-parser qwen3_coder \
  --reasoning-parser qwen3 \
  --host 0.0.0.0 --port 8000
```

> **Note:** Pass `--language-model-only` in vLLM to serve in text-only mode and maximize KV cache capacity.

## Usage with Transformers

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

model_id = "mkurman/Qwen3.5-4B-llama-prune-20"
tokenizer = AutoTokenizer.from_pretrained(model_id)
model = AutoModelForCausalLM.from_pretrained(
    model_id,
    dtype=torch.bfloat16,
    device_map="auto",
)

messages = [{"role": "user", "content": "Write a concise Python binary search."}]
inputs = tokenizer.apply_chat_template(
    messages, add_generation_prompt=True, return_tensors="pt", return_dict=True
).to(model.device)
out = model.generate(**inputs, max_new_tokens=512)
print(tokenizer.decode(out[0][inputs["input_ids"].shape[1]:], skip_special_tokens=True))
```

## Limitations & Notes

- **Zero-shot pruned**: No post-pruning fine-tuning or distillation was applied; light LoRA or logit-KD recovery can reclaim most of the remaining gap if needed.
- **Text-only**: Intended and tested for text, reasoning, coding, and tool calling (multimodal vision usage is untested).
- **License**: Inherits the Apache 2.0 license from [`Qwen/Qwen3.5-4B`](https://huggingface.co/Qwen/Qwen3.5-4B).
