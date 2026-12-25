---
license: apache-2.0
language:
- en
- zh
pipeline_tag: text-generation
base_model: Nanbeige/Nanbeige4.3-3B-Dflash2
base_model_relation: quantized
tags:
- gguf
- dflash2
- speculative-decoding
- draft-model
- llama.cpp
- nanbeige
- quantized
- agent
---

<div align="center">
<img src="figures/logo_nanbeige.png" width="220" alt="Nanbeige Logo">
</div>

<div align="center" style="line-height: 1;">
  <a href="https://huggingface.co/Nanbeige" target="_blank" style="margin: 2px;">
    <img alt="Hugging Face" src="https://img.shields.io/badge/%F0%9F%A4%97%20Hugging%20Face-Nanbeige-ffc107?color=ffc107&logoColor=white" style="display: inline-block; vertical-align: middle;"/>
  </a>
  <a href="https://modelscope.cn/organization/nanbeige" target="_blank" style="margin: 2px;">
    <img alt="ModelScope" src="https://img.shields.io/badge/%F0%9F%A4%96%20ModelScope-Nanbeige-624AFF?logo=modelscope&logoColor=white" style="display: inline-block; vertical-align: middle;"/>
  </a>
  <a href="https://github.com/Nanbeige/" target="_blank" style="margin: 2px;">
    <img alt="GitHub" src="https://img.shields.io/badge/GitHub-Nanbeige-181717?logo=github&logoColor=white" style="display: inline-block; vertical-align: middle;"/>
  </a>
</div>

<div align="center" style="line-height: 1;">
  <a href="https://x.com/nanbeige" target="_blank" style="margin: 2px;">
    <img alt="Twitter" src="https://img.shields.io/badge/Twitter-Nanbeige-000000?logo=x&logoColor=white" style="display: inline-block; vertical-align: middle;"/>
  </a>
  <a href="https://discord.gg/H6pNjbt8Ad" target="_blank" style="margin: 2px;">
    <img alt="Discord" src="https://img.shields.io/badge/Discord-Join%20Chat-5865F2?logo=discord&logoColor=white" style="display: inline-block; vertical-align: middle;"/>
  </a>
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B/blob/main/figures/wechat.png" target="_blank" style="margin: 2px;">
    <img alt="WeChat" src="https://img.shields.io/badge/WeChat-Nanbeige-brightgreen?logo=wechat&logoColor=white" style="display: inline-block; vertical-align: middle;"/>
  </a>
</div>

# <span id="Introduction">1. Introduction</span>

This repository contains the official **GGUF** weights of **[Nanbeige4.3-3B-Dflash2](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-Dflash2)** — the [DFlash2](https://inco.ai/blog/dflash2/) block-diffusion speculative decoding draft model for **[Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B)**, built for local inference in **llama.cpp** alongside **[Nanbeige/Nanbeige4.3-3B-GGUF](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-GGUF)**.

The draft model has `5` layers (`872M` parameters) and proposes `7` draft tokens per step (`block_size = 8`, verified together with `1` anchor token in a single target forward pass) while preserving the target model's output distribution.

- **Target Model**: [Nanbeige/Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) ([GGUF](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-GGUF), 3B non-embedding parameters, up to 512K context)
- **Other Formats**: [BF16](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) · [FP8](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-FP8) · [INT8](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT8) · [INT4](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT4) · [GGUF](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-GGUF) · [DFlash2](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-Dflash2) · **DFlash2-GGUF**

# <span id="Files">2. Available Files</span>

Converted from [Nanbeige/Nanbeige4.3-3B-Dflash2](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-Dflash2) using upstream `ggml-org/llama.cpp`.

| File | Precision | Size | Suggested Use |
|---|---|---:|---|
| `Nanbeige4.3-3B-Dflash2-BF16.gguf` | `BF16` | 1.63 GiB | Full-precision reference or custom re-quantization |
| `Nanbeige4.3-3B-Dflash2-Q8_0.gguf` | `Q8_0` | 888 MiB | High-precision local draft |
| `Nanbeige4.3-3B-Dflash2-Q6_K.gguf` | `Q6_K` | 687 MiB | Balanced precision and memory footprint |
| `Nanbeige4.3-3B-Dflash2-Q4_K_M.gguf` | `Q4_K_M` | 490 MiB | **Recommended**: lowest memory footprint and fastest local drafting |

# <span id="Inference-Settings">3. Inference Settings</span>

The target chat template supports the following options:

- `enable_thinking`: controls whether the model generates reasoning traces (`True` by default; set to `False` for fast non-thinking mode).
- `preserve_thinking`: controls whether reasoning from earlier assistant turns is kept across multi-turn conversations (`False` for general chat/QA; `True` for multi-turn tool use, office tasks, and coding agents).
- `tools` / `tool_call_format`: pass `tools` to enable tool calling (`"xml"` recommended; `"json"` is also supported).

Context length: up to **524,288 tokens (512K)**.

| Scenario | Temperature | Top_p | Top_k | Max New Tokens | `preserve_thinking` |
|---|---:|---:|---:|---:|---|
| Agentic and tool-use tasks | 1.0 | 0.95 | 20 | 65,536 | `True` |
| Reasoning and chat tasks | 0.6 | 0.95 | 20 | 131,072 | `False` |

# <span id="Quickstart">4. Quickstart</span>

## llama.cpp

Requires **`llama.cpp >= v1.1.0`** (with `nanbeige` and `draft-dflash2` support). Always pass `--spec-draft-n-max 7` (matching `block_size - 1 = 7`; the default is `3`).

### OpenAI-Compatible Server (`llama-server`)

```bash
llama-server \
  -hf Nanbeige/Nanbeige4.3-3B-GGUF:Q6_K \
  -hfd Nanbeige/Nanbeige4.3-3B-Dflash2-GGUF:Q4_K_M \
  --spec-type draft-dflash2 \
  --spec-draft-n-max 7 \
  --host 0.0.0.0 --port 8080 \
  --jinja \
  --reasoning-format deepseek \
  -ngl 99 -ngld 99 \
  -fa on \
  -c 65536 \
  --temp 0.6 --top-p 0.95 --top-k 20
```

```bash
curl http://localhost:8080/v1/chat/completions \
  -H "Content-Type: application/json" \
  -d '{
    "model": "Nanbeige4.3-3B",
    "messages": [{"role": "user", "content": "Which number is bigger, 9.11 or 9.8?"}],
    "temperature": 0.6,
    "top_p": 0.95,
    "top_k": 20,
    "chat_template_kwargs": {"enable_thinking": true}
  }'
```

For agentic / tool-use tasks, set `--temp 1.0` (or `"temperature": 1.0` in requests) and pass `"preserve_thinking": true` in `chat_template_kwargs`. To run local files instead of `-hf` / `-hfd`, use `-m ./Nanbeige4.3-3B-Q6_K.gguf -md ./Nanbeige4.3-3B-Dflash2-Q4_K_M.gguf`. Adjust `-c` to fit device memory (up to `524288`).

### Quantized KV Cache (Long Context / Low Memory)

Standard FP16 KV cache is used by default. For long contexts or memory-constrained devices, append 8-bit KV cache flags for both the target and draft models alongside `-fa on`:

```bash
-ctk q8_0 -ctv q8_0 -ctkd q8_0 -ctvd q8_0
```

## Download Local Files

```bash
pip install -U huggingface_hub
hf download Nanbeige/Nanbeige4.3-3B-GGUF \
  --include "Nanbeige4.3-3B-Q6_K.gguf" \
  --local-dir ./models
hf download Nanbeige/Nanbeige4.3-3B-Dflash2-GGUF \
  --include "Nanbeige4.3-3B-Dflash2-Q4_K_M.gguf" \
  --local-dir ./models
```

# <span id="Contact">5. Contact</span>

For questions or feedback, please join [Discord](https://discord.gg/H6pNjbt8Ad). For business inquiries, please submit your request through the [Google Form](https://forms.gle/HMSqwCx2oQB3Q1MUA) or [Feishu Form](https://my.feishu.cn/share/base/form/shrcn3QJSh2NWh5fjzYJ0DE8Jpe).

# <span id="Citation">6. Citation</span>

If you find our model useful or would like to use it in your own work, please cite this project:

```bibtex
@misc{nanbeige43_3b_2026,
      title        = {Nanbeige4.3-3B},
      author       = {Nanbeige Team},
      year         = {2026},
      publisher    = {Hugging Face},
      howpublished = {\url{https://huggingface.co/Nanbeige/Nanbeige4.3-3B}}
}
```
