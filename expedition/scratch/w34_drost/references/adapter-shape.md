# Choosing the Adapter Shape Before You Spend Money

Decide before training whether you ever want standalone weights (to run locally in `llama.cpp`, self-host on vLLM/SGLang, or share) or will only ever call the adapter on Tinker.

## Why the Decision Comes First

`thinkingmachines/Inkling-2-Mini` releases its 128 routed experts in **NVFP4** (layers `0–19`) and **MXFP8** (layers `20–23`). Each 4-bit expert weight stores two FP4 E2M1 values per byte with per-16-element FP8 scales plus per-tensor amax/denominator constants. Adding a small LoRA update (`rel_delta ≈ 1–4%`) to a 4-bit weight requires dequantizing to FP32, adding `B @ A`, and requantizing back to FP4 — whose quantization step is wide enough to round small updates back toward zero.

When `train_mlp=False` (`--adapter release`), Tinker places LoRA adapters **only** on the **145 BF16 tensors**:
- 6 attention projections (`wq_du`, `wk_dv`, `wv_dv`, `wo_ud`, `wr_du`, `gate_attn`) across each of the **24 physical layers** = `144` tensors (note: because physical layers `6..17` loop 3× per token, adapting those 12 physical attention blocks shapes 36 of the 48 logical layer visits!).
- `language_model.lm_head` → `model.llm.unembed.weight` = `1` tensor.
- Loop controllers (`model.llm.layers.6..17.controllers.*`), routers, short convolutions, norms, embeddings, NVFP4/MXFP8 experts, vision tower, and `mtp.safetensors` remain **untouched byte-for-byte**.

The merge is then exact in FP32 (`W <- bf16(fp32(W) + (alpha/r) * B @ A)`), preserves every shard's exact byte count, runs in **~5.5 seconds** on a laptop CPU, and converts directly into a **17.6 GB native NVFP4 GGUF**.

## The Two Presets in `scripts/train.py`

| Preset | Rank | `train_attn` | `train_mlp` | `train_unembed` | Trainable params | Downloaded adapter | Exact local merge & NVFP4 GGUF? |
| --- | ---: | :---: | :---: | :---: | ---: | ---: | --- |
| `release` (default) | 32 | yes | **no** | yes | ~26.1M | 99.5 MB | **Yes** (~5.5s on laptop CPU) |
| `full` | 8 | yes | yes | yes | ~1.3B | ~5.2 GB | **No** — serve on Tinker only |

### Why rank 32 for `release` and rank 8 for `full`

- With experts adapted (`full`), 128 experts × 24 layers hold huge capacity; **rank 8** is plenty, whereas rank 64 on MoE bases memorized surface artefacts of training transcripts.
- With experts frozen (`release`), all adaptation lives in the 24 physical attention blocks and `lm_head`. Raising the rank from 8 to **32** restores expressive headroom while keeping the downloaded `adapter_model.safetensors` at **99.5 MB** (`313 MB` training state / `104 MB` sampler on Tinker).
- On our 46.9M-token dataset (`1,073` rows, 135 steps, `$35.17`), `--adapter release` (`r32`) matched `--adapter full` (`r8`) on validation NLL (`0.874 → 0.808` trainer `test/nll`; `0.792 → 0.738` token-weighted held-out NLL) and gained **+4.5 pp** over the base card on SWE-Bench Pro v2 Hard (`82.4%` vs `77.9%`).

## Two SDK Nuances Handled by the Skill

1. **Sync + async LoRA constructors (`tinker>=0.40.1`):** `tinker_cookbook.supervised.train.Config` exposes `lora_rank` but not `train_attn` / `train_mlp` / `train_unembed`, and `train.main` calls `ServiceClient.create_lora_training_client_async`. `scripts/train.py` patches **both** `create_lora_training_client` and `create_lora_training_client_async` and logs `[lora] ... train_attn=... train_mlp=... train_unembed=...` at job start so you can verify the exact flags sent.
2. **`adapter_config.json` says `"target_modules": "all-linear"` even when `train_mlp=False`:** Tinker writes `"all-linear"` in the exported PEFT config regardless of module switches. Always inspect the actual keys inside `adapter_model.safetensors` (`290` tensors = `145` modules × `lora_A`/`lora_B`) via `python scripts/merge_lossless.py check --adapter-dir ...`.
