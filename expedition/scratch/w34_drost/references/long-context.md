# Long Context on `Inkling-2-Mini` (64K Train → Native 1M Sample)

## No 256K Transplant Needed on Tinker

If you have used `finetune-inkling-2-small`, note a major simplification on `Inkling-2-Mini`:
- On `Inkling-2-Small`, the standard Tinker SKU capped sampling at 64K and required transplanting weights onto `:peft:262144` to reach 256K.
- On **`thinkingmachines/Inkling-2-Mini`**, Tinker trains rows up to **65,536 tokens**, and the resulting `tinker://<run-id>:train:0/sampler_weights/<step>` **natively serves the full 1,048,576-token (1M) context window** out of the box (verified with prompts past `1,047,000` tokens and `max_tokens=128000`).

Why a 64K LoRA transfers cleanly to 1M:
- `Inkling-2-Mini` uses **learned per-head relative-bias attention** (not RoPE frequency scaling) and was pre-trained natively to 1M tokens.
- Adapting attention projections (`r32`, `rel_delta ≈ 1–4%`) at 64K preserves long-range retrieval: `Tess-4.5-26B-A3B` scored **67.2% (338 / 503)** on **LongBench v2** across contexts up to 1M tokens, edging past the base model card's **66.9%** (`68.5%` on the `long` split).

## Prompt Caching on Multi-Turn Agent Loops

Because `tml_v0` has `has_extension_property = True`, earlier-turn `<|thinking|>` blocks remain verbatim in the prefix on every subsequent turn of an agent trajectory.
- Never strip or rewrite historical thinking blocks between turns in your agent harness; mutating the prefix busts the KV cache on every step.
- On Tinker (`$0.15/M` uncached prompt vs **`$0.015/M` cached prompt** — a **10×** discount), multi-turn SWE-Bench Pro trajectories (`50–120` turns per task) achieved a **98.6% prompt-cache hit rate** automatically.
- On local `llama-server` (`--reasoning-preserve`), SGLang, and vLLM, keeping historical thinking intact lets slot/radix prefix caching reuse almost the entire prompt on every tool step, turning multi-second re-prefills into sub-100ms incremental prefills.

## Context Sizing When Self-Hosting Locally (`llama.cpp`)

Even though only 24 physical layers allocate KV cache (middle layers `6..17` reuse their physical layer's KV slot across loop iterations rather than allocating 48 separate KV caches), KV memory still governs how far you can push `-c` on single-device hardware:

| Hardware | Recommended `llama-server` flags | Tested context | Steady VRAM / Unified RAM | Throughput |
| --- | --- | ---: | ---: | --- |
| Apple Silicon Mac (32 GB+) | `-c 262144 -np 1 -fa on` + `mmproj` + DSpark (`--spec-type draft-dspark --spec-draft-n-max 7`) | **256K** | ~24–27 GB | **49–68 tok/s** (`39–40` without DSpark) |
| Apple Silicon Mac (64 GB+) | Same flags with `-c 524288` or `-c 1048576` (`-ctk q8_0 -ctv q8_0` for 1M) | **512K–1M** | ~32–46 GB | **49–68 tok/s** |
| Single 24 GB GPU (RTX 4090) — **max context** | `-ngl 99 --fit off -c 262144 -np 1 -fa on -ctk q8_0 -ctv q8_0` (**no** DSpark, **no** `mmproj`) | **256K** | **23.3 / 24.5 GiB** flat | **74–92 tok/s** |
| Single 24 GB GPU (RTX 4090) — **max speed** | `-ngl 99 --fit off -c 204800 -np 1 -fa on -ctk q8_0 -ctv q8_0` + DSpark + `-ctkd q4_0 -ctvd q4_0` | **200K** | ~23.6 / 24.5 GiB | **~158 tok/s** |

> **Warning (24 GB CUDA VMM OOM trap):** Do **not** run `-c 262144` with default `--fit on`, F16 KV, and DSpark on a 24 GB GPU. It appears to boot with ~533 MiB free, then crashes mid-session with `CUDA error: out of memory` inside FlashAttention (`ggml_cuda_vmm_alloc`) once the prompt crosses ~27K tokens. Always pass `--fit off -ctk q8_0 -ctv q8_0` (`PROFILE=cuda24` in `scripts/serve_gguf.sh`). Avoid `q4_0` on the **main** model's KV cache (`-ctk`/`-ctv`), which caused late-context reasoning loops past ~90K tokens; `q4_0` on the **draft** KV (`-ctkd`/`-ctvd`) is safe because the target model verifies every token.
