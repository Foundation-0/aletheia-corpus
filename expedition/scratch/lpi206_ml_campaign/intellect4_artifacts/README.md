---
license: mit
library_name: vllm
pipeline_tag: text-generation
base_model:
- deepseek-ai/DeepSeek-V4-Flash-Base
base_model_relation: finetune
language:
- en # TODO: confirm the languages
tags:
- prime-intellect
- prime-rl
- verifiers
- prime-agent
- rlm
- agentic
- reinforcement-learning
- mixture-of-experts
- mxfp8
---

<!-- markdownlint-disable html -->

# INTELLECT-4

<div align="center">
<img src="banner.png" alt="Prime Intellect Logo" />
</div>

<p align="center">
    <strong>INTELLECT-4: A native RLM for long-horizon agentic work</strong>
</p>

<p align="center">
  <a href="https://huggingface.co/PrimeIntellect/INTELLECT-4-BF16">BF16</a> | <strong>MXFP8</strong>
</p>

<div align="center" style="line-height: 1;">
  <a href="https://www.primeintellect.ai/papers/intellect-4.pdf"><img alt="Technical Report" src="https://img.shields.io/badge/Technical_Report-PDF-000000" style="display: inline-block; vertical-align: middle;"/></a>
  <a href="https://www.primeintellect.ai/blog/intellect-4"><img alt="Blog" src="https://img.shields.io/badge/Blog-INTELLECT--4-000000" style="display: inline-block; vertical-align: middle;"/></a>
</div>
<div align="center" style="line-height: 1;">
  <a href="https://github.com/PrimeIntellect-ai/prime-rl"><img alt="prime-rl" src="https://img.shields.io/badge/Trained_with-prime--rl-000000?logo=github" style="display: inline-block; vertical-align: middle;"/></a>
  <a href="https://github.com/PrimeIntellect-ai/verifiers"><img alt="verifiers" src="https://img.shields.io/badge/Trained_with-verifiers-000000?logo=github" style="display: inline-block; vertical-align: middle;"/></a>
</div>
<div align="center" style="line-height: 1;">
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-MIT-000000" style="display: inline-block; vertical-align: middle;"/></a>
</div>

## Overview

**INTELLECT-4** is a Mixture-of-Experts model with 284B total and 13B active parameters. We post-trained it from [DeepSeek-V4-Flash-Base](https://huggingface.co/deepseek-ai/DeepSeek-V4-Flash-Base) for long-running agentic work.

INTELLECT-4 is natively trained to be a recursive language model (RLM). It acts by writing Python in a persistent kernel. It calls tools from code, compacts its own context to work past the context window, and delegates subtasks to sub-agents. We recommend trying it out in [Prime Agent](https://github.com/PrimeIntellect-ai/prime-agent), our RLM harness.

[![Mean benchmark score versus inference cost for six models. INTELLECT-4 scores 54.3% overall, 43.2% on coding and 62.0% on knowledge work.](./pareto-frontier.png)](https://huggingface.co/PrimeIntellect/INTELLECT-4/resolve/main/pareto-frontier.png)

## Model summary

| | |
|---|---|
| **Architecture** | Mixture-of-Experts (DeepSeek-V4-Flash) |
| **Parameters** | 284B total, 13B active |
| **Base model** | [DeepSeek-V4-Flash-Base](https://huggingface.co/deepseek-ai/DeepSeek-V4-Flash-Base) |
| **Reasoning efforts** | `low`, `high`, `max` |
| **Context length** | 1M tokens |
| **Modality** | Text only |
| **Precision** | MXFP8 |
| **Harness** | [Prime Agent](https://github.com/PrimeIntellect-ai/prime-agent) (native RLM) |
| **Renderer** | Custom renderer from [renderers](https://github.com/PrimeIntellect-ai/renderers). No Jinja chat template. |
| **License** | [MIT](LICENSE) |

## Evaluation

We evaluate INTELLECT-4 in its native RLM harness. We run the other models in production harnesses: Claude Code for GLM-5.3 Flash, DeepSeek Harness for DeepSeek-V4-Flash-0731, and Pi for Inkling 2 and Beam 1.0. Every model runs at its highest reasoning setting, with its recommended sampling parameters. DeepSeek-V4-Flash-0731 is the closest comparison, because it shares our base model.

Scores are percentages unless otherwise noted. Higher is better. **Bold** marks the best score in each row, and <u>underlining</u> marks second place.

<table>
<thead>
<tr>
  <th align="left">Benchmark</th>
  <th align="center" style="text-align: center; white-space: nowrap; background-color: rgba(133, 104, 219, 0.29);"><strong>INTELLECT-4</strong></th>
  <th align="center" style="text-align: center; white-space: nowrap;">GLM-5.3<br/>Flash</th>
  <th align="center" style="text-align: center; white-space: nowrap;">DS-V4<br/>Flash-0731</th>
  <th align="center" style="text-align: center; white-space: nowrap;">Inkling 2<br/>Small</th>
  <th align="center" style="text-align: center; white-space: nowrap;">Inkling 2<br/>Mini</th>
  <th align="center" style="text-align: center; white-space: nowrap;">Beam<br/>1.0</th>
</tr>
</thead>
<tbody>
<tr>
  <td align="left">Active / total parameters</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);"><small>13B/284B</small></td>
  <td align="center" style="text-align: center;"><small>18B/320B</small></td>
  <td align="center" style="text-align: center;"><small>13B/284B</small></td>
  <td align="center" style="text-align: center;"><small>17B/594B</small></td>
  <td align="center" style="text-align: center;"><small>3.4B/26.4B</small></td>
  <td align="center" style="text-align: center;"><small>23.4B/501B</small></td>
</tr>
<tr>
  <td align="left">DeepSWE 1.1</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);">58.0</td>
  <td align="center" style="text-align: center;"><u>63.7</u></td>
  <td align="center" style="text-align: center;">54.4</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>72.1</strong></td>
  <td align="center" style="text-align: center;">48.2</td>
  <td align="center" style="text-align: center;">44.4</td>
</tr>
<tr>
  <td align="left">SWE-sweep</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>2.35</strong></td>
  <td align="center" style="text-align: center;">0.76</td>
  <td align="center" style="text-align: center;">0.47</td>
  <td align="center" style="text-align: center;"><u>2.24</u></td>
  <td align="center" style="text-align: center;">0.54</td>
  <td align="center" style="text-align: center;">0.47</td>
</tr>
<tr>
  <td align="left">ProgramBench (alm. res.)</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>16.5</strong></td>
  <td align="center" style="text-align: center;"><u>16.0</u></td>
  <td align="center" style="text-align: center;">6.5</td>
  <td align="center" style="text-align: center;">14.5</td>
  <td align="center" style="text-align: center;">1.0</td>
  <td align="center" style="text-align: center;">2.0</td>
</tr>
<tr>
  <td align="left">Terminal-Bench 2.1</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);">81.0</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>84.3</strong></td>
  <td align="center" style="text-align: center;"><u>82.7</u></td>
  <td align="center" style="text-align: center;">81.3</td>
  <td align="center" style="text-align: center;">71.6</td>
  <td align="center" style="text-align: center;">80.2</td>
</tr>
<tr>
  <td align="left">AutomationBench v1.0.6</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>74.5</strong></td>
  <td align="center" style="text-align: center;"><u>70.0</u></td>
  <td align="center" style="text-align: center;">65.3</td>
  <td align="center" style="text-align: center;">64.1</td>
  <td align="center" style="text-align: center;">60.0</td>
  <td align="center" style="text-align: center;">64.9</td>
</tr>
<tr>
  <td align="left">PI-AutomationBench</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>89.5</strong></td>
  <td align="center" style="text-align: center;"><u>87.6</u></td>
  <td align="center" style="text-align: center;">86.9</td>
  <td align="center" style="text-align: center;">85.8</td>
  <td align="center" style="text-align: center;">83.9</td>
  <td align="center" style="text-align: center;">82.8</td>
</tr>
<tr>
  <td align="left">EnterpriseOps-Gym</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);"><u>45.0</u></td>
  <td align="center" style="text-align: center;">39.9</td>
  <td align="center" style="text-align: center;">42.7</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>46.8</strong></td>
  <td align="center" style="text-align: center;">42.0</td>
  <td align="center" style="text-align: center;">43.3</td>
</tr>
<tr>
  <td align="left">APEX-Agents 1.1 (pass@1)</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>64.3</strong></td>
  <td align="center" style="text-align: center;">52.8</td>
  <td align="center" style="text-align: center;">55.3</td>
  <td align="center" style="text-align: center;"><u>56.2</u></td>
  <td align="center" style="text-align: center;">51.9</td>
  <td align="center" style="text-align: center;">48.8</td>
</tr>
<tr>
  <td align="left">GDP.pdf 1.0</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);"><u>16.3</u></td>
  <td align="center" style="text-align: center;">15.4</td>
  <td align="center" style="text-align: center;">11.0</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>25.2</strong></td>
  <td align="center" style="text-align: center;">10.5</td>
  <td align="center" style="text-align: center;">11.6</td>
</tr>
<tr>
  <td align="left">PI-OfficeQA v2</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>76.3</strong></td>
  <td align="center" style="text-align: center;">73.1</td>
  <td align="center" style="text-align: center;">70.8</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>76.3</strong></td>
  <td align="center" style="text-align: center;">49.0</td>
  <td align="center" style="text-align: center;">58.7</td>
</tr>
<tr>
  <td align="left">HLE-Diamond (text only)</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>68.3</strong></td>
  <td align="center" style="text-align: center;">42.9</td>
  <td align="center" style="text-align: center;">63.9</td>
  <td align="center" style="text-align: center;"><u>64.3</u></td>
  <td align="center" style="text-align: center;">42.9</td>
  <td align="center" style="text-align: center;">40.3</td>
</tr>
<tr>
  <td align="left">RuneScapeBench<br/>(30m log-skill)</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);"><u>5.19</u></td>
  <td align="center" style="text-align: center;">3.83</td>
  <td align="center" style="text-align: center;">4.20</td>
  <td align="center" style="text-align: center;">5.01</td>
  <td align="center" style="text-align: center;">3.93</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>5.26</strong></td>
</tr>
<tr>
  <td align="left">FutureSim (Brier Skill)</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);"><u>0.117</u></td>
  <td align="center" style="text-align: center;">0.111</td>
  <td align="center" style="text-align: center;">0.074</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>0.126</strong></td>
  <td align="center" style="text-align: center;">0.024</td>
  <td align="center" style="text-align: center;">0.111</td>
</tr>
<tr>
  <td align="left">GameDevBench</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.09);">58.1</td>
  <td align="center" style="text-align: center; background-color: rgba(133, 104, 219, 0.29);"><strong>60.4</strong></td>
  <td align="center" style="text-align: center;">44.7</td>
  <td align="center" style="text-align: center;"><u>58.9</u></td>
  <td align="center" style="text-align: center;">33.9</td>
  <td align="center" style="text-align: center;">45.9</td>
</tr>
</tbody>
</table>

<sub>PI-AutomationBench and PI-OfficeQA v2 are our audited variants of AutomationBench and OfficeQA Pro v2, with corrected task specifications. INTELLECT-4 is text-only, so on GDP.pdf it reads the text that LiteParse extracts from each PDF.</sub>

## Quickstart

### 1. Use it in [Prime Agent](https://github.com/PrimeIntellect-ai/prime-agent)

We recommend using INTELLECT-4 in [Prime Agent](https://github.com/PrimeIntellect-ai/prime-agent), the harness that we co-train it for. Install [Prime Agent](https://github.com/PrimeIntellect-ai/prime-agent) and start it in your project:

```bash
curl -fsSL https://app.primeintellect.ai/prime-agent/install.sh | sh
prime-agent
```

### 2. Use it standalone in Prime Inference

Call INTELLECT-4 through [Prime Inference](https://docs.primeintellect.ai/inference/overview), our OpenAI-compatible API. Create an API key on [app.primeintellect.ai](https://app.primeintellect.ai) and set it as `PRIME_API_KEY`:

```bash
curl https://api.pinference.ai/api/v1/chat/completions \
  -H "Authorization: Bearer $PRIME_API_KEY" \
  -H "Content-Type: application/json" \
  -d '{
    "model": "PrimeIntellect/INTELLECT-4",
    "messages": [{"role": "user", "content": "Write a Python script that renames every photo in a folder to its EXIF capture date."}],
    "reasoning_effort": "high"
  }'
```

`reasoning_effort` takes `low`, `high` or `max` (the default).

### 3. Serve it yourself

Serve INTELLECT-4 with vLLM. The `intellect4` tokenizer mode, reasoning parser and tool-call parser are required. Support for INTELLECT-4 is on vLLM `main` and is expected in vLLM 0.37.0. Until that release, install a nightly build:

```bash
uv pip install -U vllm --torch-backend=auto --extra-index-url https://wheels.vllm.ai/nightly
```

```bash
vllm serve PrimeIntellect/INTELLECT-4 \
  --tensor-parallel-size 4 \
  --kv-cache-dtype fp8 \
  --tokenizer-mode intellect4 \
  --reasoning-parser intellect4 \
  --tool-call-parser intellect4 \
  --enable-auto-tool-choice
```

**Sampling.** We strongly recommend temperature 1.0 and top-p 0.95. The model's `generation_config.json` sets these values, and vLLM uses them as the default sampling parameters.

### 4. Render prompts with `renderers`

INTELLECT-4 has no Jinja chat template. Render prompts with the [renderers](https://github.com/PrimeIntellect-ai/renderers) library. It takes Chat Completions messages and returns token IDs directly.

```bash
uv add 'renderers[transformers]'
```

**[TODO: state the first renderers release with INTELLECT-4 support]**

```python
from renderers import create_renderer
from renderers.base import load_tokenizer

tok = load_tokenizer("PrimeIntellect/INTELLECT-4")
# depth sets the reasoning effort: "low", "high" or "max" (the default).
r = create_renderer(tok, chat_template_kwargs={"depth": "high"})

tools = [{
    "type": "function",
    "function": {
        "name": "bash",
        "description": "Run a shell command.",
        "parameters": {
            "type": "object",
            "properties": {"command": {"type": "string"}},
            "required": ["command"],
        },
    },
}]
messages = [{"role": "user", "content": "Is our pinned torch version supported?"}]
prompt_ids = r.render_ids(messages, tools=tools)

# Send prompt_ids to your endpoint and stop on r.get_stop_token_ids().
# It returns completion_ids.
parsed = r.parse_response(completion_ids, tools=tools, prompt_ids=prompt_ids)
# parsed.reasoning_content, parsed.content, parsed.tool_calls

# Extend the next turn. Do not re-render the history.
next_prompt_ids = r.bridge_to_next_turn(
    previous_prompt_ids=prompt_ids,
    previous_completion_ids=completion_ids,
    new_messages=[{"role": "tool", "content": "torch==2.4.1"}],
    tools=tools,
).token_ids
```

## Open source

| Project | What it does |
|---|---|
| [prime-rl](https://github.com/PrimeIntellect-ai/prime-rl) | Asynchronous RL and SFT at scale |
| [verifiers](https://github.com/PrimeIntellect-ai/verifiers) | Library for RL environments and evaluations |
| [prime-agent](https://github.com/PrimeIntellect-ai/prime-agent) | RLM harness for long-running agentic work |
| [nano-rlm](https://github.com/PrimeIntellect-ai/nano-rlm) | Minimal RLM harness, used in training |
| [renderers](https://github.com/PrimeIntellect-ai/renderers) | Prompt renderers for training and inference |

## License

INTELLECT-4 is released under the [MIT License](LICENSE).

## Citation

```bibtex
@misc{intellect4,
  title={INTELLECT-4},
  author={Prime Intellect Team},
  year={2026},
  url={https://huggingface.co/PrimeIntellect/INTELLECT-4}
}
```
