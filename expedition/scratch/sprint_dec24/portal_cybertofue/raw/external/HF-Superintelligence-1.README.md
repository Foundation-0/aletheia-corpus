---
license: apache-2.0
language:
  - en
library_name: transformers
pipeline_tag: text-generation
model-index:
  - name: Superintelligence-1
    results:
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: openai/gsm8k
          name: GSM8K
          config: main
          split: test
        metrics:
          - type: accuracy
            value: 18.95
            name: pass@1 (0-shot)
          - type: accuracy
            value: 23.58
            name: maj@8 (0-shot)
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: HuggingFaceH4/MATH-500
          name: MATH-500
          split: test
        metrics:
          - type: accuracy
            value: 4.00
            name: pass@1 (0-shot)
          - type: accuracy
            value: 7.20
            name: maj@8 (0-shot)
          - type: accuracy
            value: 19.00
            name: pass@8 (0-shot)
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: allenai/ai2_arc
          name: ARC-Challenge
          config: ARC-Challenge
          split: test
        metrics:
          - type: acc_norm
            value: 27.30
            name: acc_norm (0-shot, lm-eval)
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: allenai/ai2_arc
          name: ARC-Easy
          config: ARC-Easy
          split: test
        metrics:
          - type: accuracy
            value: 47.52
            name: acc (0-shot, lm-eval)
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: allenai/sciq
          name: SciQ
          split: test
        metrics:
          - type: accuracy
            value: 79.40
            name: acc (0-shot, lm-eval)
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: allenai/winogrande
          name: WinoGrande
          config: winogrande_xl
          split: validation
        metrics:
          - type: accuracy
            value: 50.91
            name: acc (0-shot, lm-eval)
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: Rowan/hellaswag
          name: HellaSwag
          split: validation
        metrics:
          - type: acc_norm
            value: 31.79
            name: acc_norm (0-shot, lm-eval)
      - task:
          type: text-generation
          name: Text Generation
        dataset:
          type: ybisk/piqa
          name: PIQA
          split: validation
        metrics:
          - type: accuracy
            value: 58.71
            name: acc (0-shot, lm-eval)
---

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/logo-light.svg" />
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/logo.svg?v=3" />
    <img src="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/logo.svg?v=3" alt="Superintelligence" width="84" />
  </picture>
</p>

<h1 align="center">Superintelligence 1</h1>

<p align="center">
  72.9M SOTA frontier reasoning language model.
</p>

<p align="center">
  Superintelligence 1 is a <strong>72.9M-parameter</strong> frontier reasoning language model trained on just <strong>20B tokens</strong>, and the first release in the <a href="https://github.com/CyberTofue/Superintelligence-1">Superintelligence</a> ecosystem. It sets the SOTA sub-100M reasoning frontier, outperforming billion-parameter models up to <strong>2,400x larger</strong> (including <code>GPT-3 175B</code>, <code>LaMDA 137B</code>, <code>LLaMA-1 13B</code>, <code>Llama-2 13B</code>, <code>Gemma 1 2B</code>, <code>BLOOM 1.7B</code>, and <code>Pythia 1B</code>) across math and science reasoning while using <strong>100x to 300x fewer training tokens</strong> than modern small models.
</p>

## Benchmarks

Superintelligence 1 (`v1.1.0`, 72.9M params, 20B tokens) beats every major open model under 400M on GSM8K math reasoning alongside `Gemma 1 2B`, `TinyLlama 1.1B`, `Qwen1.5 0.5B`, `Falcon 7B`, `Llama-2 7B`, `LLaMA-1 13B`, `LaMDA 137B`, and `GPT-3 175B`, while also beating `Llama-2 13B` on single-try competition math (`MATH-500`) and `BLOOM 1.7B` / `Pythia 1B` on `ARC-Challenge`. Single-answer scores are shown below; 8-try voting reaches **23.58%** on GSM8K and **7.20%** on MATH-500 (`19.00%` pass@8).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-gsm8k-dark.png?v=3" />
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-gsm8k.png?v=3" />
    <img src="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-gsm8k.png?v=3" alt="Math Reasoning GSM8K Benchmark" width="100%" />
  </picture>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-science-dark.png?v=3" />
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-science.png?v=3" />
    <img src="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-science.png?v=3" alt="Hard Science and Competition Math Benchmarks" width="100%" />
  </picture>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-general-dark.png?v=3" />
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-general.png?v=3" />
    <img src="https://raw.githubusercontent.com/CyberTofue/Superintelligence-1/master/assets/bench-general.png?v=3" alt="General Knowledge and Commonsense Benchmarks" width="100%" />
  </picture>
</p>

| Benchmark | Superintelligence 1 (72.9M) | Notable Larger & Peer Models Beaten |
| :--- | :---: | :--- |
| **GSM8K** | **18.95%** *(23.58% with 8-try voting)* | `LLaMA-1 13B` (17.8%, 178x), `Gemma 1 2B` (17.7%, 27x), `MobileLLM-R1 140M` (16.3%, 210x data), `GPT-3 175B` (15.6%, 2,400x), `Llama-2 7B` (14.6%, 96x), `LaMDA 137B` (14.3%, 1,879x), `Qwen1.5 0.5B` (12.2%, 7x), `LLaMA-1 7B` (11.0%), `SmolLM2 360M` (7.4%, 200x data), `Falcon 7B` (6.8%), `TinyLlama 1.1B` (1.4%, 150x data), `Gemma 3 270M` (1.4%, 300x data), `SmolLM2 135M` (1.4%) |
| **MATH-500** | **4.00%** *(7.20% maj@8 · 19.00% pass@8)* | Single-try beats `Llama-2 13B` (3.9%, 178x), `LLaMA-1 13B` (3.9%), `LLaMA-1 7B` (2.9%), `Llama-2 7B` (2.5%), `PaLM 8B` (1.5%); 8-try voting also beats `GPT-3 175B` (5.2%) & `MobileLLM-R1 140M Base` (4.6%) |
| **ARC-Challenge** | **27.30%** | `BLOOM 1.7B` (26.9%, 23x), `Pythia 1B` (26.5%, 14x), `BLOOM 1.1B` (25.7%, 15x), `Pythia 410M` (24.3%), `BLOOM 560M` (24.1%), `OPT-350M` (23.9%), `Pythia 160M` (23.3%), `OPT-125M` (22.8%), `GPT-2 124M` (22.7%), `Pythia 70M` (22.1%) |
| **SciQ** | **79.40%** | `OPT-125M` (75.1%), `OPT-350M` (74.8%, 4.8x), `Pythia 160M` (74.1%), `Pythia 70M` (60.1%), `GPT-Neo 125M` (55.0%) |
| **ARC-Easy** | **47.52%** | `OPT-350M` (44.0%, 4.8x), `GPT-2 124M` (43.8%), `Pythia 160M` (43.5%), `OPT-125M` (43.5%), `GPT-Neo 125M` (38.5%), `Pythia 70M` (37.4%) |
| **WinoGrande** | **50.91%** | `BLOOM 560M` (50.4%, 7.7x), `OPT-125M` (50.3%), `GPT-Neo 125M` (49.1%), `GPT-2 124M` (48.5%) |
| **HellaSwag** | **31.79%** | `OPT-125M` (31.3%), `GPT-2 124M` (31.1%), `Pythia 160M` (30.2%), `Pythia 70M` (27.3%) |
| **PIQA** | **58.71%** | `Pythia 70M` (53.2%) |

### Reproduce Benchmarks

```bash
pip install lm-eval accelerate
lm_eval --model hf \
  --model_args pretrained=plasmova/Superintelligence-1,trust_remote_code=True,dtype=bfloat16 \
  --tasks arc_easy,arc_challenge,hellaswag,piqa,winogrande,sciq \
  --batch_size 64
```

## Quickstart

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

model_id = "plasmova/Superintelligence-1"
tokenizer = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True)
model = AutoModelForCausalLM.from_pretrained(
    model_id,
    trust_remote_code=True,
    dtype=torch.bfloat16,
    device_map="auto",
)

messages = [
    {"role": "system", "content": "Reasoning effort: medium"},
    {"role": "user", "content": "A store sells notebooks for $3 each and pens for $1.50 each. If Maya buys 4 notebooks and 6 pens, how much does she spend in total?"},
]

prompt = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
inputs = tokenizer(prompt, return_tensors="pt").to(model.device)
outputs = model.generate(**inputs, max_new_tokens=512, do_sample=False)
print(tokenizer.decode(outputs[0][inputs.input_ids.shape[1]:], skip_special_tokens=False))
```

## Serving

### vLLM

```bash
pip install git+https://github.com/CyberTofue/superintelligence-vllm.git
vllm serve plasmova/Superintelligence-1 --trust-remote-code --dtype bfloat16
```

### llama.cpp and Ollama

Pre-quantized GGUF weights (`F16`, `Q8_0`, `Q4_K_M`) are available at [plasmova/Superintelligence-1-GGUF](https://huggingface.co/plasmova/Superintelligence-1-GGUF). Native GGUF conversion and C++ inference are supported on the [`superintelligence`](https://github.com/CyberTofue/llama.cpp/tree/superintelligence) branch of `llama.cpp`:

```bash
git clone -b superintelligence https://github.com/CyberTofue/llama.cpp.git
cd llama.cpp
cmake -B build && cmake --build build --config Release -j
python convert_hf_to_gguf.py plasmova/Superintelligence-1 --remote --outfile superintelligence-1-f16.gguf --outtype f16
./build/bin/llama-quantize superintelligence-1-f16.gguf superintelligence-1-q4_k_m.gguf Q4_K_M
./build/bin/llama-cli -m superintelligence-1-q4_k_m.gguf -sys "Reasoning effort: medium"
```

## Reasoning Effort Levels

Control reasoning depth at inference time via the system prompt:

- `Reasoning effort: none` (direct final answer with empty `<think></think>`)
- `Reasoning effort: low` (concise reasoning)
- `Reasoning effort: medium` (balanced step-by-step reasoning)
- `Reasoning effort: high` (extended multi-step reasoning)

## Architecture

- 72.9M parameter deep-and-thin decoder-only transformer (20 layers, `d_model` 512, 8Q/2KV GQA, 2048 context)
- Sandwich RMSNorm (pre- and post-sublayer), SwiGLU (`d_ff` 1408), and tied embeddings
- Dual-base shared RoPE (theta 10k local / 100k global)
- QK normalization, Value Residual connections, and head-specific Gated Attention
- Hybrid sliding-window (1024) and global attention (every 4th layer, including final layer)
- Final logit soft-capping (30.0)
- Trained from scratch on 20B tokens, followed by effort-bucketed concise CoT + multi-turn chat SFT, Round 1 SAPO reinforcement learning, and `v1.1.0` KL-anchored multi-turn polish + Round 2 math/science SAPO RL
