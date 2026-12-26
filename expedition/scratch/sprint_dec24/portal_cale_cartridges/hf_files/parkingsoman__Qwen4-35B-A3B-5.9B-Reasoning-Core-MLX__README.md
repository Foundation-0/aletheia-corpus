---
library_name: mlx
license: apache-2.0
base_model: mlx-community/Qwen4-35B-A3B-oQ3e-mtp
language:
- en
tags:
- mlx
- qwen4_moe
- apple-silicon
- pruning
- mixture-of-experts
- reasoning-core
- zero-sgd
- research
---

# Qwen4-35B-A3B — 5.9B Reasoning Core (Early Prototype, MLX)

> **⚠️ EARLY RESEARCH PROTOTYPE — NOT THE FINAL MODEL:** This checkpoint is an early work-in-progress prototype shared so people can poke at it, run their own evals, and build on the research. **It will certainly still be buggy** — it solves a real chunk of multi-step logic and tool-use tasks with **zero gradient training (zero SGD)**, **but it still loops fairly often** on unfamiliar prompts, trivia questions, or long `<think>` chains. Don't expect a polished production model yet!

This is a **standalone MLX checkpoint** of Cale's **`R2_FullH_a05`** (`5.90B` active language parameters, `4-bit` packed sparse MoE) carved directly from `Qwen/Qwen4-35B-A3B` (via `mlx-community/Qwen4-35B-A3B-oQ3e-mtp`) using zero-SGD geometric pruning + additive recovery Hessian OBS.

- **No 35B parent download needed at inference time**
- **No `Cale_Experimentation` or `omlx` repo checkout needed**
- **Storage vs. RAM:** Total download is **`~22.7 GB`** because Qwen4 includes a **`12.8 GB`** 4-bit n-gram PLE table (`ple-*.safetensors`), which stays **mmap'd on SSD (`~0 GB` RAM)** via `mlx-vlm`'s native `ple-store.json`. Resident RAM is only **`~9.9 GB`** on Apple Silicon.

### Prototype Benchmark & Standalone Verification Notes

- **Source checkpoint (`R2_FullH_a05`, zero-SGD, 5.90B):** `9/12` on `V1–V12` (`11/12` in standalone `B=12` eval), `3/6` on unseen cross-pillar holdout `X1–X6` (`3/3` error recovery), `11/18` on 3-Axis Microscope, `0/6` trivia leaks
- **Exported 4-bit standalone bundle (`run.py`, offline `HF_HUB_OFFLINE=1`):** cold load `~1.1–1.9s`, peak RSS **`9.57 GiB`** (fits on 16 GB Apple Silicon Macs with SSD-mmap PLE), **`52–60 tok/s`** greedy decode on M5 Max

## Quick Start (Apple Silicon Mac)

```bash
hf download parkingsoman/Qwen4-35B-A3B-5.9B-Reasoning-Core-MLX --local-dir qwen4-5.9b-core
cd qwen4-5.9b-core
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt

# Single prompt
.venv/bin/python run.py "Compute (17 * 29) - 43 step by step, then state the final integer." --max-tokens 512 --stats

# System prompt + custom task
.venv/bin/python run.py --system "Reply with only a Python arithmetic expression." \
  "3 trucks carry 100 boxes each. 24 boxes are rejected from each truck. How many boxes remain?" --max-tokens 128

# Interactive chat
.venv/bin/python run.py --interactive
```

## What's Inside

| File(s) | Purpose |
|---|---|
| `backbone.safetensors` | Exact untouched 40-layer Qwen4 language backbone (`1.94B` params, `~2.58 GB`, vision & MTP stripped) |
| `packed_moe-*.safetensors` + `core_meta.json` | Pruned `4-bit` bucketed sparse MoE (`3.96B` params across 40 layers) |
| `ple-00001..00003-of-00003.safetensors` + `ple-store.json` | Qwen4 4-bit n-gram PLE table (`12.80 GB`, stays mmap'd on SSD) |
| `core_moe.py`, `run.py`, `requirements.txt` | Self-contained offline MLX loader & CLI runner |
| `tiktoken.model`, `encoding_qwen4.py`, `tokenizer_config.json` | Qwen4 segmented tiktoken chat encoder |
| `SHA256SUMS` | File checksums for verification (`shasum -a 256 -c SHA256SUMS`) |

## Known Limitations

- **Looping:** Still prone to `<think>` repetition loops on harder prompts, multi-turn error recovery edge cases, and memorized-trivia questions (where it has `0/6` trivia leaks, but rambles instead of cleanly saying *"I don't know"*).
- **Custom sparse MoE layout:** Standard `mlx_lm` / `mlx_vlm` CLI loaders do not know about the bucketed ragged-width `PackedBucketed1Shot` MoE tensors — use the included `run.py` / `core_moe.py`.

## Links & License

- Research repo & extraction code: [ParkingSoman/Cale_Experimentation](https://github.com/ParkingSoman/Cale_Experimentation)
- License: **Apache 2.0** (weights follow `Qwen/Qwen4-35B-A3B` and `mlx-community/Qwen4-35B-A3B-oQ3e-mtp`; `core_moe.py` / `run.py` are MIT).
