---
language:
  - en
  - zh
  - de
  - es
  - fr
  - ja
  - ru
  - sw
  - te
  - th
  - bn
license: other
license_name: fermion-community-license-1.1
license_link: LICENSE.md
tags:
  - neutrino-2
  - fermion-research
  - reasoning
  - looped
  - fermion-kv
  - apple-silicon
  - edge-ai
  - local-agents
pipeline_tag: text-generation
base_model: thinkingmachines/Inkling-2-Mini
base_model_relation: quantized
---

# Neutrino-2

**Neutrino-2** is a 26.4-billion-parameter reasoning model with a looped architecture, compressed **10.87×** by **Fermion Research** to **4.80 GB**. It keeps **98.8%** of the official release's accuracy across nine benchmarks (86.97% vs 88.01%) and matches or beats it on 4 of 9. Neutrino-2 is built on [Inkling-2-Mini](https://huggingface.co/thinkingmachines/Inkling-2-Mini) by Thinking Machines Lab.

- **Size:** 4.80 GB, 10.87× smaller than the 52.14 GB 16-bit weights and 4.07× smaller than the official 19.53 GB release.
- **Fanless 16 GB MacBook Air (M5):** over **100 tok/s**. **102.1 tok/s** sustained with the 131 MB speculative decoding head (98.9 with Fermion-KV at 32K), bursts up to 150 tok/s, 80.5 tok/s on math, and **17.3 tok/s** on the CPU alone. Over 6× faster than Bonsai 2.5 27B on the same laptop.
- **NVIDIA H100:** **2,073 tok/s** at batch 288 on one GPU.
- **131,072-token context in 6.3 GB of RAM** on a 16 GB MacBook Air with Fermion-KV.
- **Run it:** `pip install -U fermion-research`, then `fermion chat neutrino-2` (Apple silicon on macOS 26 or later, or an NVIDIA GPU). The open-source **Fermion Collider** agent runs on top.
- **Release post:** [fermionresearch.com/research/neutrino-2](https://www.fermionresearch.com/research/neutrino-2/)

## Files

| File | Size | SHA-256 |
|---|---:|---|
| `neutrino-2-mac.weights` (Apple silicon) | 4,841,920,896 B (4.84 GB) | `08112f22b4d24b6e71f2ea0b5f7dc01f086deab90045c36d524f78ea3a92e1e2` |
| `neutrino-2-server.weights` (NVIDIA GPUs, fermion-research 0.3.1+) | 4,795,427,584 B (4.80 GB) | `6829da9862772172c0b299a882e1529d4fbdf615f32700a428912c63bdeac7be` |
| `chat_template.jinja` | 9,552 B | `e0246c3b9a0cc37fc74a1f00fbd80179010692700c8bb5c514bc8f9466b00c23` |
| `tokenizer.json`, `config.json`, `WEIGHTS_MANIFEST.json` | small | listed in the manifest |

The speculative decoding head is in [FermionResearch/Neutrino-2-Draft](https://huggingface.co/FermionResearch/Neutrino-2-Draft). `fermion` downloads both on first run and checks every SHA-256.

## Accuracy

Neutrino-2 and the official release were run on the same nine benchmarks: 11,689 prompts, a 30,000-token thinking budget, sandboxed code execution for HumanEval+ and MBPP+, and prompt-strict IFEval.

| Benchmark | Neutrino-2 (4.80 GB) | Inkling-2-Mini (19.53 GB) | Retained |
|---|---:|---:|---:|
| **MATH-500** (500) | **98.40%** | 98.40% | 100.0% |
| **GSM8K** (1,319) | 96.36% | 96.44% | 99.9% |
| **HumanEval+** (164) | **93.29%** | 92.68% | 100.7% |
| **MGSM** (11 languages, 2,750) | **89.78%** | 89.38% | 100.4% |
| **IFEval** (prompt-strict, 541) | 89.65% | 92.98% | 96.4% |
| **MMLU-Pro** (2,000) | 82.20% | 84.05% | 97.8% |
| **GPQA-Diamond** (396) | 78.79% | 85.61% | 92.0% |
| **BFCL** (single-turn, 3,641) | **78.06%** | 76.13% | 102.5% |
| **MBPP+** (378) | 76.19% | 76.46% | 99.6% |
| **Average** | **86.97%** | **88.01%** | **98.8%** |

### Retention against other sub-2-bit releases

| Model | Size | Retention | Basis |
|---|---:|---:|---|
| **Neutrino-2** | **4.8 GB** | **98.8%** | our nine benchmarks |
| Majorana-1 | 5.6 GB | 98.3% | our nine benchmarks |
| Bonsai 2.5 27B | 6.0 GB | 97.4% | reported, 16-benchmark suite |
| Majorana-1S | 4.9 GB | 96.9% | reported, 14-benchmark suite |
| LookAtMyQuant v4 | 4.7 GB | 93.6% | our nine benchmarks |
| Loyal Pack-of-Pups | 16.1 GB | 92.0% | reported, 7-benchmark suite |
| Loyal-Puli 30B | 7.0 GB | 85.0% | reported, 8-benchmark suite |

### MMLU-Pro and GPQA-Diamond per GB

| Model | Size | MMLU-Pro | GPQA-Diamond | Avg | Points per GB |
|---|---:|---:|---:|---:|---:|
| **Neutrino-2** | **4.8 GB** | **82.2%** | **78.8%** | **80.5%** | **16.8** |
| LookAtMyQuant v4 | 4.7 GB | 79.2% | 75.0% | 77.1% | 16.4 |
| Majorana-1 | 5.6 GB | 82.0% | 77.8% | 79.9% | 14.3 |
| Gemma 4 12B QAT | 7.0 GB | 77.2% | 78.8% | 78.0% | 11.2 |
| Qwen3.5-4B | 9.3 GB | 79.1% | 76.2% | 77.7% | 8.3 |
| Official release | 19.5 GB | 84.1% | 85.6% | 84.8% | 4.3 |
| Nemotron-3.5 30B NVFP4 | 21.6 GB | 81.9% | 75.4% | 78.7% | 3.6 |
| Mistral-Small-4 119B FP8 | 120.9 GB | 78.0% | 71.2% | 74.6% | 0.6 |

Outside figures come from each model's official card or paper.

## Speed

### Fanless 16 GB MacBook Air (M5)

Every model was run on the same laptop, each on its own Metal GPU runtime.

| Model and runtime | Size | Decode (tok/s) |
|---|---:|---:|
| **Neutrino-2 with the speculative decoding head** | **4.8 GB + 131 MB** | **102.1** (80.5 math, bursts to 150) |
| **Neutrino-2 with Fermion-KV at 32K** | **4.8 GB + 131 MB** | **98.9** |
| **Neutrino-2 without the head** | **4.8 GB** | **44.4** |
| **Neutrino-2 on the CPU alone** | **4.8 GB** | **17.3** |
| AtomicChat 26B (llama.cpp Metal) | 6.9 GB | 26.3 |
| Ministral-3 8B (Metal) | 5.2 GB | 20.9 |
| Unsloth 26B (llama.cpp Metal) | 7.8 GB | 20.7 |
| LookAtMyQuant v4 (MLX) | 4.7 GB | 19.0 |
| Bonsai 2.5 27B (PrismML Metal) | 6.0 GB | 16.2 |
| Gemma 4 12B (Metal) | 7.0 GB | 14.0 |
| Loyal-Puli 30B (MLX) | 7.0 GB | 8.6 |
| Liquid LFM2.5 24B Q4 | 13.6 GB | out of memory |

### NVIDIA

Neutrino-2 runs on Linux x86_64 and Windows 10/11 with a Turing or newer NVIDIA GPU (T4, RTX 20 to 50 series, A100, L4, H100) and 8 GB or more of GPU memory. With Fermion-KV's 4-bit cache, an 8 GB GPU holds a 32K context and 16 GB or more holds the full 131K. On Windows, install PyTorch with CUDA first (`pip install torch --index-url https://download.pytorch.org/whl/cu126`).

```bash
pip install -U fermion-research
fermion chat neutrino-2
```

`fermion serve neutrino-2` starts an OpenAI-compatible server. For high-throughput serving, Neutrino-2 reaches **2,073 tok/s** on one H100 at batch 288: [fermionresearch.com/deploy](https://www.fermionresearch.com/deploy).

## 131K context with Fermion-KV

Fermion-KV is built into the runtime. Weights plus a full 131,072-token context on a 16 GB MacBook Air:

| Mode | KV cache | Total RAM | 16 GB MacBook Air |
|---|---:|---:|---|
| **Fermion-KV Compact** (`--kv compact`, and `--kv auto` at 131K) | **0.85 GB** | **6.3 GB** | fits, 6/6 needles found |
| **Fermion-KV Balanced** (`--kv auto` at 32K and 65K) | **1.01 GB** | **6.5 GB** | fits, 6/6 needles found |
| FP16 cache (`--kv fp16`) | 4.48 GB | 9.9 GB | heavy memory pressure |
| Bonsai 2.5 27B with FP16 cache | about 8.7 GB | 14.7 GB | out of memory |
| Ministral-3 8B with FP16 cache | about 18.3 GB | 23.5 GB | out of memory |
| Official release with FP16 cache | 4.48 GB | 24.0 GB | out of memory |

At 65K, Fermion-KV prefills 1.85× faster and decodes 1.35× faster than the FP16 cache. Fermion-KV ships as a compiled binary today. We will open source the full Fermion-KV source later.

## Quickstart

```bash
pip install -U fermion-research
fermion doctor                        # checks the machine, runtime and weights
fermion chat neutrino-2               # interactive chat
fermion serve neutrino-2              # OpenAI-compatible API at http://127.0.0.1:8000/v1
fermion studio neutrino-2 --ctx 131k  # browser UI on the local server
```

```python
from openai import OpenAI

client = OpenAI(base_url="http://127.0.0.1:8000/v1", api_key="local")
r = client.chat.completions.create(
    model="neutrino-2",
    messages=[{"role": "user", "content": "Prove there are infinitely many primes of the form 4k+3."}],
    extra_body={"reasoning_effort": "high"},   # "none" answers at once, with no thinking
)
print(r.choices[0].message.content)
```

Defaults: `--effort medium` (`none`, `low`, `medium` or `high`), a 16,384-token reply budget (`--max-new`) with an effort-scaled thinking budget (up to 4,096 at `medium`, 2,048 at `low`, 12,288 at `high`, and 0 at `none`) plus a thinking-loop circuit breaker, and a 32K context (`--ctx 32k|65k|131k`). Per request, the API takes `reasoning_effort`, `max_tokens`, `thinking_budget` and `enable_thinking`. The speculative decoding head is checked token by token by Neutrino-2 and steps aside above 32,768 tokens of context; `--no-spec` turns it off. Docs: [fermionresearch.com/docs/quickstart](https://www.fermionresearch.com/docs/quickstart/).

## Fermion Collider

[Fermion Collider](https://github.com/fermionresearch/collider) is an open-source (Apache-2.0) local agent interface for Neutrino-2, built on Hermes agent. It runs on Neutrino-2 through the local API, with built-in workspace tools, Python tool modules and stdio MCP servers.

```bash
collider
collider "Inspect this repo and run the test suite"
collider --mcp-config ./examples/mcp_servers.example.json
```

## Licence

The weights are released under the **Fermion Community License 1.1** (`LICENSE.md`):

| Use | Terms |
|---|---|
| Research, education and personal use | free |
| Organisations under US$1M revenue and under US$1M funding raised | free, register once |
| Larger organisations | commercial licence: [fermionresearch.com/deploy](https://www.fermionresearch.com/deploy) |

Fermion Collider and the `fermion` command line are Apache-2.0.

## Attribution

Neutrino-2 is derived from Inkling-2-Mini by Thinking Machines Lab, released under Apache-2.0. See `NOTICE`.
