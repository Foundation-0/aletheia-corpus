# Inkling 2 Mini — What the Trainer and Server Need to Know

## Architecture

- **26.4B total / 3.4B unique active / 5.4B effective active** looped mixture-of-experts (`thinkingmachines/Inkling-2-Mini`, Apache 2.0).
- **24 physical layers**, where the middle **12 layers (`layers 6..17`) execute 3× per token** via learned loop controllers (`model.llm.layers.6..17.controllers.*`), yielding **48 logical layer visits** per token.
- **128 routed experts, top-8** selected per token (`scoring_func = sigmoid`, `n_shared_experts = 0`).
- **Relative-bias attention** (ALiBi-like learned per-head bias + short convolution, not RoPE) with attention residuals and no-gamma value norm; trained natively to **1M tokens**.
- **Multimodal & speculative:** includes a vision tower and a bundled **DSpark** speculative draft head (`mtp.safetensors`). This skill trains text + tool use and copies the vision and DSpark tensors untouched.

## The Released Checkpoint Layout (20.16 GB)

Unlike `Inkling-2-Small` (~394 GB across 15 shards), `Inkling-2-Mini` fits in a **single 19.53 GB main safetensors file** (`model-00001-of-00001.safetensors`, `1,244` tensors) plus `mtp.safetensors` and configs (`20.16 GB` total):

| Part | Dtype in released checkpoint | Count |
| --- | --- | --- |
| Attention (`wq_du`, `wk_dv`, `wv_dv`, `wo_ud`, `wr_du`, `gate_attn`) × 24 physical layers | BF16 | 144 tensors |
| Unembedding head (`model.llm.unembed.weight`) | BF16 | 1 tensor |
| **Total exact-mergeable LoRA targets** | **BF16** | **145 tensors** |
| Loop controllers (`model.llm.layers.6..17.controllers.*`) | BF16 (frozen) | 144 tensors |
| Routed experts, layers `0–19` (`w13_weight`, `w2_weight` + scales/amax/denom) | **NVFP4** | frozen |
| Routed experts, layers `20–23` (`w13_weight`, `w2_weight` + scales) | **MXFP8** | frozen |
| Routers, norms, short convs, token embeddings, vision tower, `mtp.safetensors` | BF16 / F32 | frozen |

Two immediate consequences:
1. **Only BF16 attention + unembed tensors merge without requantizing** (see [adapter-shape.md](adapter-shape.md)).
2. **Merging needs no cloud GPU or big-disk box:** ~42 GB of free disk, ~32 GB RAM, and **~5.5 seconds** on a laptop CPU.

## Tokenizer, Renderer, and the `0.6.0` Silent-Fallback Trap

- **Tokenizer:** `H200kBaseChatTokenizer` (`h200k_base` vocabulary from `tml-renderers`).
- **Renderer:** `tml_v0` (`TmlV0Renderer`), registered in `tinker-cookbook` for `thinkingmachines/Inkling-2-Mini`.
- **Silent fallback trap:** `tinker-cookbook 0.6.0` / `tml-renderers 0.4.x` (which worked for `Inkling-2-Small`) did **not** register `Inkling-2-Mini` and **silently fell back to `O200kBaseChatTokenizer`** without raising an exception. Always install `tinker>=0.40.1`, `tinker-cookbook>=0.7.1`, `tml-renderers>=0.5.0`, and never bypass `scripts/inkling2.py`'s `H200k` assertion.
- **Extension property:** `renderer.has_extension_property` is `True`. Earlier-turn `<|thinking|>...<|/thinking|>` blocks remain in the prompt on subsequent turns so one `N`-turn trajectory is a single prefix-consistent training datum (and hits 98–99% prompt-cache rates at inference).

## Thinking Effort

`create_conversation_prefix_with_tools(..., effort=...)` renders `<|effort|>0.9<|/effort|>` into the system turn:

| Preset | Float | When to use |
| --- | --- | --- |
| `none` / `minimal` / `low` | `0.0` / `0.1` / `0.2` | Latency-bound classification or routing |
| `medium` | `0.5` | Light interactive use |
| `high` | `0.9` | **Default for training (`scripts/inkling2.py`), probes, and daily coding** |
| `xhigh` | `1.0` | Hard SWE / long-horizon benchmarks (`reasoning_effort="xhigh"`) |

## Tinker Variant, Context Windows, and List Prices

Check current rates at `https://thinkingmachines.ai/tinker`. Numbers verified November 2026:

| Model identifier | Train row cap | Native Tinker sample window | Train ($/M tok) | Prompt / Cached / Output ($/M tok) |
| --- | ---: | ---: | ---: | ---: |
| `thinkingmachines/Inkling-2-Mini` | 65,536 | **1,048,576 (1M)** | $0.75 | $0.15 / **$0.015** / $0.50 |

Unlike `Inkling-2-Small` (which needed a checkpoint transplant to reach 256K on Tinker), **`Inkling-2-Mini` serves its full 1,048,576-token context window on Tinker directly from `sampler_weights/<name>`** — even when trained at the 65,536-token training cap.

## Sampling Defaults

Use **`temperature=1.0, top_p=0.95, min_p=0.0`**. When serving GGUFs with `llama-server`, explicitly pass `--min-p 0.0` (overriding `llama.cpp`'s default `0.05`) alongside `--jinja --reasoning-preserve`.
