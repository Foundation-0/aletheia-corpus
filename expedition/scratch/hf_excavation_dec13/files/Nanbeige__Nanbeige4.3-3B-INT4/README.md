---
license: apache-2.0
language:
- en
- zh
pipeline_tag: text-generation
base_model: Nanbeige/Nanbeige4.3-3B
base_model_relation: quantized
tags:
- int4
- compressed-tensors
- quantization
- qat
- sglang
- vllm
- llm
- nanbeige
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

<p align="center">
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B-FP8"><b>FP8</b></a> ·
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT8"><b>INT8</b></a> ·
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B-GGUF"><b>GGUF</b></a>
</p>

# <span id="Introduction">1. Introduction</span>

This repository provides the official **INT4** weights of **[Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B)** in the `compressed-tensors` format, trained with sensitivity-aware mixed precision (asymmetric group-size 32 INT4 with symmetric group-size 128 INT8 on sensitive projections) and **QAD + Online RL-QAT**. It pairs with FP8 (`fp8_e4m3`) KV cache for serving in **SGLang** and **vLLM**.

- **Base Model**: [Nanbeige/Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) (3B non-embedding parameters, up to 512K context)
- **Other Formats**: [BF16](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) · [FP8](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-FP8) · [INT8](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT8) · **INT4** · [GGUF](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-GGUF) · [DFlash2](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-Dflash2)

# <span id="Quantization">2. Quantization Specification</span>

| Property | Value |
|---|---|
| **Base Model** | [Nanbeige/Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) |
| **Weight Quantization** | `compressed-tensors` (INT4 asymmetric `group_size=32` + sensitive projections in INT8 symmetric `group_size=128`) |
| **KV Cache** | `fp8_e4m3` |
| **Checkpoint Size** | `3.73 GiB` |
| **Supported GPUs** | NVIDIA Ampere (A100 / A800 / RTX 3090), Ada Lovelace (L40S / RTX 4090), Hopper (H100 / H800 / H20), and Blackwell (Marlin kernel) |
| **Serving Engines** | SGLang, vLLM |

# <span id="Inference-Settings">3. Inference Settings</span>

The chat template supports the following options:

- `enable_thinking`: controls whether the model generates reasoning traces (`True` by default; set to `False` for fast non-thinking mode).
- `preserve_thinking`: controls whether reasoning from earlier assistant turns is kept across multi-turn conversations (`False` for general chat/QA; `True` for multi-turn tool use, office tasks, and coding agents).
- `tools` / `tool_call_format`: pass `tools` to enable tool calling (`"xml"` recommended; `"json"` is also supported).

Context length: up to **524,288 tokens (512K)**.

| Scenario | Temperature | Top_p | Top_k | Max New Tokens | `preserve_thinking` |
|---|---:|---:|---:|---:|---|
| Agentic and tool-use tasks | 1.0 | 0.95 | 20 | 65,536 | `True` |
| Reasoning and chat tasks | 0.6 | 0.95 | 20 | 131,072 | `False` |

# <span id="Quickstart">4. Quickstart</span>

## SGLang

```bash
MODEL_PATH=Nanbeige/Nanbeige4.3-3B-INT4
python -m sglang.launch_server \
    --model-path ${MODEL_PATH} \
    --host 0.0.0.0 \
    --port 8000 \
    --tp-size 1 \
    --trust-remote-code \
    --kv-cache-dtype fp8_e4m3 \
    --mem-fraction-static 0.8 \
    --reasoning-parser nanbeige \
    --tool-call-parser nanbeige
```

## vLLM

```bash
MODEL_PATH=Nanbeige/Nanbeige4.3-3B-INT4
vllm serve ${MODEL_PATH} \
    --host 0.0.0.0 \
    --port 8000 \
    --tensor-parallel-size 1 \
    --trust-remote-code \
    --kv-cache-dtype fp8 \
    --gpu-memory-utilization 0.8 \
    --enable-auto-tool-choice \
    --reasoning-parser qwen3 \
    --tool-call-parser qwen3_coder
```

## OpenAI-Compatible API

```python
from openai import OpenAI

client = OpenAI(base_url="http://localhost:8000/v1", api_key="EMPTY")

response = client.chat.completions.create(
    model="Nanbeige/Nanbeige4.3-3B-INT4",
    messages=[{"role": "user", "content": "Which number is bigger, 9.11 or 9.8?"}],
    temperature=0.6,
    top_p=0.95,
    max_tokens=32768,
    extra_body={
        "top_k": 20,
        "chat_template_kwargs": {
            "enable_thinking": True,      # Set to False for fast non-thinking mode
            "preserve_thinking": False,   # Set to True for multi-turn agentic / tool-use tasks
        },
    },
)
print(response.choices[0].message.content)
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
