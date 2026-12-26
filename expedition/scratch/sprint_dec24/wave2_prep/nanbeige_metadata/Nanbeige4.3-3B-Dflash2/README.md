---
license: apache-2.0
language:
- en
- zh
pipeline_tag: text-generation
base_model: Nanbeige/Nanbeige4.3-3B
tags:
- dflash2
- speculative-decoding
- draft-model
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
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B"><b>BF16</b></a> ·
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B-FP8"><b>FP8</b></a> ·
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT8"><b>INT8</b></a> ·
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT4"><b>INT4</b></a> ·
  <a href="https://huggingface.co/Nanbeige/Nanbeige4.3-3B-GGUF"><b>GGUF</b></a>
</p>

# <span id="Introduction">1. Introduction</span>

This repository provides the official **[DFlash 2](https://inco.ai/blog/dflash2/)** block-diffusion draft model for **[Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B)**, accelerating speculative decoding with lossless verification in **SGLang** and **vLLM**.

- **Agentic-First Focus**: Specifically tuned for long-horizon agentic capabilities—including software engineering (SWE), terminal interaction, tool use, and office/cowork workflows over long multi-turn contexts.
- **Maintained General Performance**: Preserves strong acceptance length and end-to-end speedup across general chat, math, and coding benchmarks alongside agentic workloads.
- **Lossless Acceleration**: Matches the exact output distribution of `Nanbeige4.3-3B` while reducing decode latency and boosting serving throughput.
- **Target Model**: [Nanbeige/Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) (3B non-embedding parameters, up to 512K context)
- **Other Formats**: [BF16](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) · [FP8](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-FP8) · [INT8](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT8) · [INT4](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-INT4) · [GGUF](https://huggingface.co/Nanbeige/Nanbeige4.3-3B-GGUF) · **DFlash2**

# <span id="Draft-Model-Specification">2. Draft Model Specification</span>

| Property | Value |
|---|---|
| **Target Model** | [Nanbeige/Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) |
| **Architecture** | `DFlash2DraftModel` (5 full-attention layers, grouped convolution + low-rank candidate selector) |
| **Block Size** | `8` (1 anchor token + 7 draft tokens per verification step) |
| **Target Layer IDs** | `[1, 10, 22, 32, 40]` (across 44 unrolled target layers) |
| **Precision & Size** | BF16 (`872M` parameters, `1.63 GiB`) |
| **Context Length** | Up to `524,288` tokens (512K) |
| **Serving Engines** | SGLang, vLLM |

# <span id="Draft-Model-Performance">3. Draft Model Performance</span>

We report pooled acceptance length<sup>1</sup> separately on general-domain benchmarks and multi-turn agentic benchmarks.

## General Benchmarks (DSpark)

<table>
  <thead>
    <tr>
      <th>Category</th>
      <th>Benchmark</th>
      <th>Accept Length<sup>1</sup></th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td rowspan="3"><strong>Math</strong></td>
      <td>GSM8K</td><td><strong>6.15</strong></td>
    </tr>
    <tr><td>MATH-500</td><td><strong>5.76</strong></td></tr>
    <tr><td>AIME 2025</td><td><strong>5.22</strong></td></tr>
    <tr>
      <td rowspan="3"><strong>Coding</strong></td>
      <td>MBPP</td><td><strong>6.12</strong></td>
    </tr>
    <tr><td>LiveCodeBench</td><td><strong>5.82</strong></td></tr>
    <tr><td>HumanEval</td><td><strong>5.51</strong></td></tr>
    <tr>
      <td rowspan="3"><strong>Chat</strong></td>
      <td>MT-Bench</td><td><strong>4.20</strong></td>
    </tr>
    <tr><td>Arena-Hard</td><td><strong>3.73</strong></td></tr>
    <tr><td>Alpaca</td><td><strong>2.96</strong></td></tr>
    <tr>
      <td colspan="2"><strong><em>Overall</em></strong></td>
      <td><strong>4.49</strong></td>
    </tr>
  </tbody>
</table>

## Agentic Benchmarks

<table>
  <thead>
    <tr>
      <th>Category</th>
      <th>Benchmark</th>
      <th>Accept Length<sup>1</sup></th>
    </tr>
  </thead>
  <tbody>
    <tr><td><strong>Office</strong></td><td>GDPval</td><td><strong>4.97</strong></td></tr>
    <tr><td><strong>SWE</strong></td><td>DeepSWE</td><td><strong>6.00</strong></td></tr>
    <tr><td><strong>Terminal</strong></td><td>Terminal-Bench 2.1</td><td><strong>4.59</strong></td></tr>
    <tr>
      <td colspan="2"><strong><em>Overall</em></strong></td>
      <td><strong>5.06</strong></td>
    </tr>
  </tbody>
</table>

<small>
<sup>1</sup> Pooled acceptance length is defined as total completion tokens divided by total verification steps (<code>sum(completion_tokens) / sum(spec_verify_ct)</code>).<br>
</small>

# <span id="Inference-Settings">4. Inference Settings</span>

The chat template supports the following options:

- `enable_thinking`: controls whether the model generates reasoning traces (`True` by default; set to `False` for fast non-thinking mode).
- `preserve_thinking`: controls whether reasoning from earlier assistant turns is kept across multi-turn conversations (`False` for general chat/QA; `True` for multi-turn tool use, office tasks, and coding agents).
- `tools` / `tool_call_format`: pass `tools` to enable tool calling (`"xml"` recommended; `"json"` is also supported).

Context length: up to **524,288 tokens (512K)**.

| Scenario | Temperature | Top_p | Top_k | Max New Tokens | `preserve_thinking` |
|---|---:|---:|---:|---:|---|
| Agentic and tool-use tasks | 1.0 | 0.95 | 20 | 65,536 | `True` |
| Reasoning and chat tasks | 0.6 | 0.95 | 20 | 131,072 | `False` |

# <span id="Quickstart">5. Quickstart</span>

## SGLang

```bash
MODEL_PATH=Nanbeige/Nanbeige4.3-3B
DRAFT_MODEL_PATH=Nanbeige/Nanbeige4.3-3B-Dflash2
python -m sglang.launch_server \
    --model-path ${MODEL_PATH} \
    --trust-remote-code \
    --host 0.0.0.0 \
    --port 8000 \
    --tp-size 1 \
    --mem-fraction-static 0.8 \
    --reasoning-parser qwen3 \
    --tool-call-parser qwen3_coder \
    --speculative-algorithm DFLASH \
    --speculative-draft-model-path ${DRAFT_MODEL_PATH}
```

## vLLM

```bash
MODEL_PATH=Nanbeige/Nanbeige4.3-3B
DRAFT_MODEL_PATH=Nanbeige/Nanbeige4.3-3B-Dflash2
vllm serve ${MODEL_PATH} \
    --trust-remote-code \
    --host 0.0.0.0 \
    --port 8000 \
    --served-model-name nanbeige4.3-3b \
    --tensor-parallel-size 1 \
    --gpu-memory-utilization 0.8 \
    --reasoning-parser qwen3 \
    --enable-auto-tool-choice \
    --tool-call-parser qwen3_coder \
    --speculative-config "{\"method\": \"dflash\", \"model\": \"${DRAFT_MODEL_PATH}\", \"num_speculative_tokens\": 7}"
```

## OpenAI-Compatible API

```python
from openai import OpenAI

client = OpenAI(base_url="http://localhost:8000/v1", api_key="EMPTY")

response = client.chat.completions.create(
    model="Nanbeige/Nanbeige4.3-3B",  # Or "nanbeige4.3-3b" when using --served-model-name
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

# <span id="Contact">6. Contact</span>

For questions or feedback, please join [Discord](https://discord.gg/H6pNjbt8Ad). For business inquiries, please submit your request through the [Google Form](https://forms.gle/HMSqwCx2oQB3Q1MUA) or [Feishu Form](https://my.feishu.cn/share/base/form/shrcn3QJSh2NWh5fjzYJ0DE8Jpe).

# <span id="Citation">7. Citation</span>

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
