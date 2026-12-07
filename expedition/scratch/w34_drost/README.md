# finetune-inkling-2-mini

An [Agent Skill](https://agentskills.io) (with standalone runnable Python and Bash scripts) for LoRA fine-tuning [**`thinkingmachines/Inkling-2-Mini`**](https://huggingface.co/thinkingmachines/Inkling-2-Mini) — Thinking Machines' **26.4B total / 3.4B unique active / 5.4B effective active** looped MoE — on [Tinker](https://thinkingmachines.ai/tinker), and serving your fine-tune however fits your stack:

1. **Directly on Tinker** at its **native 1,048,576-token (1M) context window** with zero local GPU or disk (`$0.15 / $0.015 cached / $0.50` per M tokens).
2. **Locally on a MacBook or single 24 GB GPU (`llama.cpp`)** — merging losslessly on a laptop CPU in **~5.5 seconds** and converting to a **17.6 GB native NVFP4 GGUF** (`+ 642 MB mmproj + 749 MB DSpark` speculative draft).
3. **Self-hosted on a single datacenter GPU (`vLLM` / `SGLang`)** or **published to Hugging Face** (private-first, only if you choose).

Everything in this repository comes from training, merging, quantizing, serving, and benchmarking [**`migtissera/Tess-4.5-26B-A3B`**](https://huggingface.co/migtissera/Tess-4.5-26B-A3B) and [**`migtissera/Tess-4.5-26B-A3B-GGUF`**](https://huggingface.co/migtissera/Tess-4.5-26B-A3B-GGUF) (`1,073` coding trajectories + `132` self-distilled conversational rows, `46.9M` tokens, **`$35.17`** total Tinker training spend):

| Evaluation | `Inkling-2-Mini` (base) | `Tess-4.5-26B-A3B` | Delta / Notes |
| --- | ---: | ---: | --- |
| **SWE-Bench Pro v2 Hard** (`51` tasks, `xhigh`) | 77.9% | **82.4% (42 / 51)** | **+4.5 pp**; fresh-sandbox verified |
| **LongBench v2** (`503` Qs up to **1M** ctx, `xhigh`) | 66.9% | **67.2% (338 / 503)** | **+0.3 pp**; served natively at 1M from 64K SFT |
| **BenchLocal** (`150` scenarios, 8 packs, `xhigh`) | — | **81.3% (122/150) @1 · 88.0% (132/150) @3** | `15/15` bugfind-15 · `71/75` core 5 packs |
| **Held-out Validation NLL** (`57` sessions, `0.9`) | 0.7920 | **0.7378** | `-0.0542` token-weighted NLL (`896,811` loss tokens) |
| **Greeting Restraint** (`54` tools, `high`, `n=12`) | 8 / 12 plain text | **11 / 12 plain text** | `12/12` conceptual · `12/12` task tool call · `0` think leaks |

---

## Why `Inkling-2-Mini` Needs Its Own Playbook

Even compared to `finetune-inkling-2-small`, `Inkling-2-Mini` has distinct wins and sharp traps:

| Area | What Happens on `Inkling-2-Mini` | How This Skill Handles It |
| --- | --- | --- |
| **Silent tokenizer bug (`0.6.0`)** | `tinker-cookbook 0.6.0` / `tml-renderers 0.4.x` didn't register `Inkling-2-Mini` and **silently fell back to `O200kBaseChatTokenizer`** instead of `H200kBaseChatTokenizer`. | Pins `tinker>=0.40.1`, `tinker-cookbook>=0.7.1`, `tml-renderers>=0.5.0` and asserts `H200k` + `tml_v0` in [`scripts/inkling2.py`](scripts/inkling2.py). |
| **LoRA module switches (`0.40.1`)** | `train.main` calls `create_lora_training_client_async`; patching only the sync method trains a `5.2 GB` unmergeable expert adapter instead of `99.5 MB`. | [`scripts/train.py`](scripts/train.py) patches **both** sync and async constructors (`--adapter release`, `r32`, frozen experts). |
| **Native 1M Tinker context** | Unlike `Inkling-2-Small`, no 256K checkpoint transplant is required — `sampler_weights/<step>` serves **1,048,576 tokens** out of the box. | Documented & priced accurately (`$0.75/M` train; `$0.15 / $0.015 cached / $0.50` sample). |
| **5.5-second laptop merge** | Checkpoint is **20.16 GB** (`1` main shard + `mtp.safetensors`), with `145` BF16 attention + unembed targets and `144` frozen loop-controller tensors (`layers 6..17`). | [`scripts/merge_lossless.py`](scripts/merge_lossless.py) merges in FP32→BF16 on a laptop CPU in ~5.5s (~42 GB disk, zero cloud GPUs). |
| **Native 17.6 GB NVFP4 GGUF** | `llama.cpp` PR `#33062` (`--outtype auto`) preserves layers `0–19` NVFP4 experts directly, but fails if `.venv`'s `gguf` shadows `$LLAMA_CPP/gguf-py`. | [`scripts/make_gguf.sh`](scripts/make_gguf.sh) enforces `PYTHONPATH="$LLAMA_CPP/gguf-py"` and exports NVFP4 + BF16 `mmproj` + BF16 `dspark`. |
| **24 GB GPU FlashAttention OOM** | Default `--fit on` + F16 KV + DSpark on an RTX 4090 crashes at ~27K tokens inside `ggml_cuda_vmm_alloc`. | [`scripts/serve_gguf.sh`](scripts/serve_gguf.sh) includes `PROFILE=metal` (Mac + DSpark, `49–68 tok/s`) and `PROFILE=cuda24` (RTX 4090 flat `23.3 GiB` @ 256K, `74–92 tok/s`, or `158 tok/s` @ 200K w/ DSpark). |

---

## Install as an Agent Skill

Point Claude Code, Codex, OpenCode, or Antigravity at this directory:

```bash
# Claude Code (project or personal skill)
mkdir -p ~/.claude/skills
ln -s /path/to/finetune-inkling-2-mini ~/.claude/skills/finetune-inkling-2-mini

# Codex / OpenCode / Antigravity
mkdir -p ~/.agents/skills
ln -s /path/to/finetune-inkling-2-mini ~/.agents/skills/finetune-inkling-2-mini
```

---

## 5-Minute Offline Quick Start (Zero Cost, No API Key Required)

Run the entire offline pipeline — synthetic multi-turn thinking + tool trajectories, `H200k` rendering & group split, training batch smoke test, and lossless looped-MoE merge self-test — without spending a cent:

```bash
uv venv .venv --python 3.12
source .venv/bin/activate
uv pip install -r requirements.txt

# 1. Generate synthetic coding-agent + greeting rows
python scripts/make_synthetic_rows.py --out demo/rows.jsonl --sessions 24 --chats 4

# 2. Validate, render with tml_v0 + H200k, and split by session group
python scripts/prepare_dataset.py --input demo/rows.jsonl --name demo --out-dir demo/datasets --val-fraction 0.2

# 3. Run the offline trainer smoke test & cost estimator (no Tinker call without --train)
python scripts/train.py --dataset demo/datasets/demo --adapter release

# 4. Verify lossless FP32->BF16 merge math & NVFP4 / loop-controller preservation
python scripts/merge_lossless.py selftest
```

---

## End-to-End Pipeline Overview

| Step | Script | Network / Cost | Purpose |
| --- | --- | --- | --- |
| **2** | [`scripts/prepare_dataset.py`](scripts/prepare_dataset.py) | Offline (free) | Normalize `messages`/`tools`, enforce `65,536` `H200k` cap, group split, SHA-256s & cost report |
| **3** | [`scripts/conversational_slice.py`](scripts/conversational_slice.py) | `--dry-run` free; live <$1 | Self-distil plain-text greetings, questions & planning from `Inkling-2-Mini` |
| **4** | [`scripts/train.py`](scripts/train.py) | Smoke test free; `--train` `$0.75/M` tok | LoRA SFT on Tinker (`--adapter release` `r32` mergeable default, or `--adapter full` `r8`) |
| **5** | [`scripts/probe.py`](scripts/probe.py) | Pennies (or free local) | Greeting / conceptual / task behaviour check on Tinker (native **1M** ctx) or `--base-url` |
| **6** | [`scripts/merge_lossless.py`](scripts/merge_lossless.py) | Offline (~5.5s on laptop CPU) | Exact `bf16(fp32(W) + (alpha/r)*B@A)` merge on 145 BF16 tensors; keeps NVFP4 & loop controllers intact |
| **7** | [`scripts/merge_check.py`](scripts/merge_check.py) | `render`/`compare` free | Token-by-token logprob & masked NLL parity between Tinker and SGLang |
| **8a** | [`scripts/make_gguf.sh`](scripts/make_gguf.sh) | Offline (~25s local) | Export `17.6 GB` native NVFP4 GGUF + `642 MB` BF16 `mmproj` + `749 MB` BF16 `dspark` |
| **8b** | [`scripts/serve_gguf.sh`](scripts/serve_gguf.sh) | Local (`llama-server`) | Ready-to-run profiles for Apple Silicon (`metal`) and single 24 GB GPUs (`cuda24`) |

Steps 6–8 are completely optional if you serve directly from Tinker (`tinker://<run-id>:train:0/sampler_weights/final`). Nothing in this skill ever uploads weights anywhere unless you explicitly run your own upload commands.

---

## Typical Costs (Tinker List Prices, Nov 2026)

| Operation | Rate | Reference (`46.9M` train tokens, `1,073` rows) |
| --- | --- | --- |
| LoRA SFT (`1` epoch, `65,536` cap) | `$0.75 / M` tokens | **`$35.17`** (`135` steps at `batch_size=8`) |
| Conversational slice (`150` rows) | `$0.15 / $0.50` per M prompt/out | **~$0.50 – $1.00** |
| Behaviour probe (`3` probes × `8` samples) | `$0.15 / $0.015 cached / $0.50` | **<$0.10** |
| Local merge + NVFP4 GGUF export | Laptop CPU + ~42 GB disk | **$0.00** (~5.5s merge + ~25s GGUF) |

---

## Repository Layout

```text
finetune-inkling-2-mini/
├── SKILL.md                      # Agent Skill entry point & guardrails
├── README.md                     # Quick start, proof numbers, cost & workflow overview
├── requirements.txt              # Verified package floors (tinker>=0.40.1, cookbook>=0.7.1, tml-renderers>=0.5.0)
├── .env.example                  # TINKER_API_KEY / WANDB_API_KEY / optional HF_TOKEN
├── LICENSE                       # MIT
├── scripts/
│   ├── inkling2.py               # Shared tml_v0 + H200k renderer, normalizer & validator
│   ├── make_synthetic_rows.py    # Offline synthetic rows for pipeline dry-runs
│   ├── prepare_dataset.py        # Dataset validator, H200k token counter & group splitter
│   ├── conversational_slice.py   # On-policy conversational self-distillation
│   ├── train.py                  # Offline smoke test + Tinker LoRA SFT launcher
│   ├── probe.py                  # Greeting / no-tool / task behaviour probe
│   ├── merge_lossless.py         # Exact FP32->BF16 local merge + selftest
│   ├── merge_check.py            # Per-token logprob & masked NLL parity checker
│   ├── make_gguf.sh              # Native NVFP4 GGUF + mmproj + DSpark converter
│   └── serve_gguf.sh             # Hardware-tuned llama-server launcher (Mac Metal & 24 GB CUDA)
└── references/
    ├── model-facts.md
    ├── adapter-shape.md
    ├── training.md
    ├── behaviour.md
    ├── long-context.md
    ├── export-merge-serve.md
    ├── evaluation.md
    └── lessons-learned.md
```

## License

MIT License — Copyright (c) 2026 Migel Tissera. Note that `thinkingmachines/Inkling-2-Mini` weights are licensed under **Apache 2.0** by Thinking Machines Lab; preserve upstream `LICENSE` and `NOTICE` files if you redistribute merged or quantized derivatives.
