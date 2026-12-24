---
base_model: Qwen/Qwen4-35B-A3B
base_model_relation: finetune
datasets:
- DSFFGFG456/fable-5-coding-and-debugging-traces
license: apache-2.0
library_name: gguf
pipeline_tag: text-generation
tags:
- qwen4
- qwen4-35b-a3b
- fable-5
- coding
- distilled
- gguf
- moe
- llama.cpp
- agentic
- code
- reasoning
---

<div align="center">

# Qwen4-35B-A3B · Fable-5 Coding Distill (GGUF)

**Fable 5's coding & debugging workflow distilled into a local 35B-A3B MoE — only 3B active parameters per token.**

[![Buy Me a Coffee](https://img.shields.io/badge/Buy%20Me%20a%20Coffee-Support%20my%20work-FFDD00?style=for-the-badge&logo=buymeacoffee&logoColor=black)](https://buymeacoffee.com/banyohavlusu23)

[![Base Model](https://img.shields.io/badge/Base-Qwen4--35B--A3B-blue?style=flat-square)](https://huggingface.co/Qwen/Qwen4-35B-A3B)
[![Teacher](https://img.shields.io/badge/Teacher-Fable%205-orange?style=flat-square)](https://huggingface.co/datasets/DSFFGFG456/fable-5-coding-and-debugging-traces)
[![Quants](https://img.shields.io/badge/GGUF-Q8__0%20%E2%86%92%20IQ2__XXS-green?style=flat-square)](#included-files)
[![LoRA](https://img.shields.io/badge/BF16%20LoRA-Included-purple?style=flat-square)](#included-files)
[![License](https://img.shields.io/badge/License-Apache%202.0-lightgrey?style=flat-square)](https://huggingface.co/Qwen/Qwen4-35B-A3B)

[All Collections](https://huggingface.co/banyohavlusu23/collections) ·
[Qwen4 Frontier Distills](https://huggingface.co/collections/banyohavlusu23/qwen4-35b-a3b-frontier-distills-6b1f26816175265f257bf82c) ·
[Coder Models](https://huggingface.co/collections/banyohavlusu23/coder-models-6b1f26847b76066ab7e6f5fa) ·
[Agents & Tool Callers](https://huggingface.co/collections/banyohavlusu23/agents-and-tool-callers-6b1f2686d5c4f52b0256b6cc)

</div>

---

<div align="center">

## ☕ Like this model? Support my work: [buymeacoffee.com/banyohavlusu23](https://buymeacoffee.com/banyohavlusu23)

</div>

1-epoch native BF16 LoRA fine-tune of [`Qwen/Qwen4-35B-A3B`](https://huggingface.co/Qwen/Qwen4-35B-A3B) on [`DSFFGFG456/fable-5-coding-and-debugging-traces`](https://huggingface.co/datasets/DSFFGFG456/fable-5-coding-and-debugging-traces), merged in FP32 into BF16 shards, and exported to 7 ready-to-run GGUFs (`Q8_0` down to `IQ2_XXS`) plus the raw BF16 LoRA adapter (`adapter_bf16.safetensors`).

## Highlights

- **Fable 5 coding style, locally.** Distilled on Fable 5's coding and debugging trajectories: read the problem, reason, fix, explain.
- **35B total, 3B active.** Mixture-of-experts architecture — keep the experts in system RAM (`--n-cpu-moe`) and run it even on an 8 GB laptop GPU.
- **7 quants from 13.7 GB to 39.6 GB.** Covers everything from 48 GB+ workstations (`Q8_0`) to 12–16 GB GPUs or CPU-only setups (`IQ2_XS` / `IQ2_XXS`).
- **Native tool calling.** Qwen4's `<tool_call>` format via `llama-server --jinja`, drop-in ready for OpenCode, Cline, Roo, and any OpenAI-compatible client.
- **Raw BF16 LoRA included.** `adapter_bf16.safetensors` lets you merge this distill into your own Qwen4-35B-A3B build.

## Two Files Required: Quant + Engram (`--ple`) Table

> **Important:** Qwen4-35B-A3B uses a 20.5B-value per-layer n-gram embedding table (engram / PLE, `per_layer_token_embd.weight`). Because the fine-tune leaves it untouched, **the GGUFs here omit it to save you ~22 GB per download**. Download the engram table once and pass it with `--ple` — without it, `llama.cpp` will not start.

| Engram table | Size | Source |
|---|---|---|
| `Q8_0` *(recommended)* | 21.8 GB | [`banyohavlusu23/Qwen4-35B-A3B-PLE-Q8_0-GGUF`](https://huggingface.co/banyohavlusu23/Qwen4-35B-A3B-PLE-Q8_0-GGUF) → `Qwen4-35B-A3B-PLE-Q8_0.gguf` |
| `IQ4_NL` *(smaller)* | 11.5 GB | [`unsloth/Qwen4-35B-A3B-GGUF`](https://huggingface.co/unsloth/Qwen4-35B-A3B-GGUF) → `engram/Qwen4-35B-A3B-engram-IQ4_NL.gguf_file` |

*Already running Unsloth's Qwen4-35B-A3B quants? Your existing table (`-00002-of-00002.gguf` or `engram/` file) works directly with `--ple`.*

```bash
# 1. Download a quant (e.g. Q4_K_M)
hf download banyohavlusu23/Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF \
    Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q4_K_M.gguf --local-dir .

# 2. Download the engram table (pick one — Q8_0 recommended, or IQ4_NL to save RAM)
hf download banyohavlusu23/Qwen4-35B-A3B-PLE-Q8_0-GGUF Qwen4-35B-A3B-PLE-Q8_0.gguf --local-dir .
# hf download unsloth/Qwen4-35B-A3B-GGUF engram/Qwen4-35B-A3B-engram-IQ4_NL.gguf_file --local-dir .
```

## Which Quant Should I Pick?

| Your machine | Recommended quant | Notes |
|---|---|---|
| **48 GB+ VRAM** | `Q8_0` | Highest quality |
| **32 GB VRAM** | `Q6_K` | Near-`Q8_0` quality |
| **24 GB VRAM** | `Q4_K_M` | Default choice |
| **20 GB VRAM** | `IQ4_XS` | Balanced size & quality |
| **16 GB VRAM** | `Q3_K_M` + `--n-cpu-moe 8` | Offloads a few expert layers to RAM |
| **12–16 GB VRAM / CPU-only** | `IQ2_XS` / `IQ2_XXS` | Smallest; pair with the `IQ4_NL` engram table |
| **8 GB VRAM laptop** | `Q4_K_M` + `--n-cpu-moe 99` | Attention on GPU, experts in system RAM (48 GB+ RAM) |

The engram table lives in system RAM (`-ot per_layer_token_embd=CPU`), so it does not use VRAM — budget **21.8 GB RAM** for `Q8_0` or **11.5 GB RAM** for `IQ4_NL`. If a quant is slightly too large for your GPU, increase `--n-cpu-moe N` to push the first `N` layers' experts to CPU until it fits.

## Included Files

| Quant | Filename | Size |
|---|---|---|
| `Q8_0` | `Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q8_0.gguf` | 39.6 GB |
| `Q6_K` | `Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q6_K.gguf` | 30.5 GB |
| `Q4_K_M` | `Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q4_K_M.gguf` | 22.0 GB |
| `IQ4_XS` | `Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-IQ4_XS.gguf` | 19.7 GB |
| `Q3_K_M` | `Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q3_K_M.gguf` | 17.4 GB |
| `IQ2_XS` | `Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-IQ2_XS.gguf` | 14.7 GB |
| `IQ2_XXS` | `Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-IQ2_XXS.gguf` | 13.7 GB |
| `LoRA (BF16)` | `adapter_bf16.safetensors` | Rank-32 BF16 LoRA (attention + GatedDeltaNet + shared expert; routers frozen) |

<details>
<summary><b>Build note for Q8_0, Q6_K, IQ2_XS, IQ2_XXS</b></summary>

`Q8_0`, `Q6_K`, `IQ2_XS`, and `IQ2_XXS` (added 2026-12-13) were built by merging `adapter_bf16.safetensors` directly into Unsloth's [`Qwen4-35B-A3B-GGUF`](https://huggingface.co/unsloth/Qwen4-35B-A3B-GGUF) `Q8_0` / `UD-Q6_K` / `UD-IQ2_XS` / `UD-IQ2_XXS` backbones. The 220 tensors touched by the LoRA are kept in F16; all remaining tensors are Unsloth's, byte for byte. Both IQ2 builds were verified with the `IQ4_NL` engram table.

</details>

## Quickstart (`llama.cpp` / OpenCode / Cline / Roo)

Requires a `llama.cpp` build with Qwen4 and `--ple` support.

```bash
llama-server \
  -m Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q4_K_M.gguf \
  --ple Qwen4-35B-A3B-PLE-Q8_0.gguf \
  -ot per_layer_token_embd=CPU \
  -c 65536 \
  -ngl 999 \
  --jinja \
  --cache-type-k q8_0 --cache-type-v q8_0 \
  --host 127.0.0.1 --port 8091
```

- `-ot per_layer_token_embd=CPU` keeps the engram table in system RAM instead of VRAM.
- Using the smaller table? Swap `--ple` to `engram/Qwen4-35B-A3B-engram-IQ4_NL.gguf_file`.
- **Coding agents (OpenCode / Cline / Roo):** `--jinja` enables Qwen4's native `<tool_call><function=...>` XML tool calling. Add `--no-reasoning-preserve` or `--chat-template-kwargs '{"reasoning_effort":"low"}'` for snappier turns on tighter VRAM.

<details>
<summary><b>Python OpenAI-compatible client (with tool calling)</b></summary>

```python
from openai import OpenAI

client = OpenAI(base_url="http://127.0.0.1:8091/v1", api_key="none")
resp = client.chat.completions.create(
    model="qwen4-fable",
    messages=[{"role": "user", "content": "This test fails with KeyError: 'id'. Find the bug and fix it:\n\n<paste code + traceback>"}],
    tools=[{
        "type": "function",
        "function": {
            "name": "run_tests",
            "description": "Run the project's test suite and return the output",
            "parameters": {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]},
        },
    }],
)
print(resp.choices[0].message)
```

</details>

<details>
<summary><b>OpenCode (<code>opencode.json</code>) &amp; Cline / Roo setup</b></summary>

```json
{
  "$schema": "https://opencode.ai/config.json",
  "provider": {
    "llamacpp": {
      "npm": "@ai-sdk/openai-compatible",
      "name": "llama.cpp (local)",
      "options": { "baseURL": "http://127.0.0.1:8091/v1" },
      "models": { "qwen4-fable": { "name": "Qwen4-35B-A3B Fable-5 Distill" } }
    }
  }
}
```

For **Cline / Roo**, select the **OpenAI Compatible** provider, set Base URL to `http://127.0.0.1:8091/v1`, and use any API key.

</details>

## Ollama

Ollama has no `--ple` option, so importing a quant on its own fails with `tensor 'per_layer_token_embd.weight' not found`. `make_ollama.py` pairs the quant with an engram table so Ollama (0.40.21 or newer) can import both:

```bash
hf download banyohavlusu23/Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF make_ollama.py --local-dir .
python make_ollama.py Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q4_K_M.gguf \
    engram/Qwen4-35B-A3B-engram-IQ4_NL.gguf_file ollama-fable
cd ollama-fable
ollama create qwen4-fable -f Modelfile
ollama run qwen4-fable
```

The script writes a copy of both files, and you can delete the `ollama-fable` folder after `ollama create`.

## LM Studio

LM Studio has no `--ple` option either, so a quant on its own fails with `tensor 'per_layer_token_embd.weight' not found`. Use the same script and write the pair straight into your LM Studio models folder (shown under **My Models**):

```bash
hf download banyohavlusu23/Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF make_ollama.py --local-dir .
python make_ollama.py Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF-Q4_K_M.gguf \
    engram/Qwen4-35B-A3B-engram-IQ4_NL.gguf_file \
    "YOUR_LM_STUDIO_MODELS_FOLDER/banyohavlusu23/Qwen4-Fable-5-with-engram"
```

It shows up as one model. Keep both files in that folder, and update the llama.cpp runtime in LM Studio if needed (tested with 2.89.0).

## How It Was Trained

```text
Qwen4-35B-A3B (BF16 backbone + CPU PLE)
 ├── Attention + GatedDeltaNet + shared_expert ──▶ BF16 LoRA (r=32, α=32) ──▶ FP32 merge ──▶ 7 GGUFs
 ├── MoE routers                               ──▶ frozen
 └── 20.5B PLE engram table                    ──▶ frozen (loaded via --ple)
```

| Parameter | Value |
|---|---|
| **Base model** | `Qwen/Qwen4-35B-A3B` (native BF16 backbone, CPU PLE) |
| **Teacher / Dataset** | Fable 5 via [`DSFFGFG456/fable-5-coding-and-debugging-traces`](https://huggingface.co/datasets/DSFFGFG456/fable-5-coding-and-debugging-traces) |
| **Samples** | 400 curated trajectories (`max_seq=4096`, assistant-only loss masking) |
| **Schedule** | 1 epoch, `lr=5e-5`, cosine decay, effective batch size 8 (50 optimizer steps) |
| **Loss** | `0.6559` → `0.4947` |
| **Merge** | Shard-by-shard FP32-accumulated merge into BF16 safetensors |

## More from This Family

Same base, same recipe, different frontier teachers — see the [Qwen4-35B-A3B Frontier Distills](https://huggingface.co/collections/banyohavlusu23/qwen4-35b-a3b-frontier-distills-6b1f26816175265f257bf82c) collection.

> **Already downloaded the `--ple` engram table?** You don't need to download it again — it works with every Qwen4-35B-A3B model below, including [`Unbound-Lucid`](https://huggingface.co/banyohavlusu23/Qwen4-35B-A3B-Unbound-Lucid-GGUF) (built to stop agentic coding drift in long sessions).

| Model | Teacher | Focus |
|---|---|---|
| **Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF** *(this repo)* | Fable 5 | Coding & debugging |
| [Qwen4-35B-A3B-DeepSeek-V4.1-Flash-Coding-Distilled-GGUF](https://huggingface.co/banyohavlusu23/Qwen4-35B-A3B-DeepSeek-V4.1-Flash-Coding-Distilled-GGUF) | DeepSeek-V4.1-Flash | Competitive coding |
| [Qwen4-35B-A3B-GLM-5.2-Coding-Distilled-GGUF](https://huggingface.co/banyohavlusu23/Qwen4-35B-A3B-GLM-5.2-Coding-Distilled-GGUF) | GLM-5.2 | Coding & debugging |
| [Qwen4-35B-A3B-Kimi-K3-Coding-Distilled-GGUF](https://huggingface.co/banyohavlusu23/Qwen4-35B-A3B-Kimi-K3-Coding-Distilled-GGUF) | Kimi K3 | Coding & debugging |
| [Qwen4-35B-A3B-Unbound-Lucid-GGUF](https://huggingface.co/banyohavlusu23/Qwen4-35B-A3B-Unbound-Lucid-GGUF) | — | Agentic coding grounded in your repo |

Need something smaller? Check [Coder Models](https://huggingface.co/collections/banyohavlusu23/coder-models-6b1f26847b76066ab7e6f5fa): [Inkling-2-Mini-Compact-Coder-8GB](https://huggingface.co/banyohavlusu23/Inkling-2-Mini-Compact-Coder-8GB-GGUF) fits entirely on an 8 GB GPU at 128K context, [Obsessive-1.7B](https://huggingface.co/banyohavlusu23/Obsessive-1.7B-GGUF) is a strict citation-only web researcher, and [Qwen3.5-4B-Web-Designer](https://huggingface.co/banyohavlusu23/Qwen3.5-4B-Web-Designer-GGUF) builds complete single-file web pages on a laptop ([live gallery](https://huggingface.co/spaces/banyohavlusu23/Qwen3.5-4B-Web-Designer-Gallery)).

## Acknowledgements

- [Qwen](https://huggingface.co/Qwen) for Qwen4-35B-A3B.
- [`DSFFGFG456`](https://huggingface.co/DSFFGFG456) for the Fable 5 coding and debugging traces.
- [Unsloth](https://huggingface.co/unsloth) for the Qwen4-35B-A3B GGUF backbones and the `IQ4_NL` engram table.
- [llama.cpp](https://github.com/ggml-org/llama.cpp) for Qwen4 and `--ple` support.

## Citation

```bibtex
@misc{qwen4_fable5_coding_distill_2026,
  title        = {Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF},
  author       = {Muzaffer Mahi Can (banyohavlusu23)},
  year         = {2026},
  howpublished = {\url{https://huggingface.co/banyohavlusu23/Qwen4-35B-A3B-Fable-5-Coding-Distilled-GGUF}}
}
```

---

*Built by **Muzaffer Mahi Can** — follow for more local coding & agentic builds on [Hugging Face](https://huggingface.co/banyohavlusu23) · [X (@mahi17939311)](https://x.com/mahi17939311) · [GitHub](https://github.com/muzaffermahi).*
