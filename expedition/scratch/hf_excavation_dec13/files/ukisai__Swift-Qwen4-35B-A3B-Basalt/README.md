---
license: apache-2.0
license_link: https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B/blob/main/LICENSE
pipeline_tag: image-text-to-text
tags:
- basalt
- nvfp4
- mxfp8
- blackwell
- qwen4
- moe
- reasoning
- efficient-thinking
- token-efficient
- post-training
- agentic
- terminal-bench
- quantized
base_model: ukisai/Swift-Qwen4-35B-A3B
base_model_relation: quantized
---

<div align="center">
  <a href="https://ukisai.com"><img src="https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B/resolve/main/ukisai-banner.png" alt="UkisAI" style="width:100%;max-width:100%;height:auto;display:block;margin-bottom:0.6em;" /></a>
  <div style="display:flex;justify-content:center;gap:0.6em;margin-bottom:1em;">
    <a href="https://ukisai.com"><strong>Website</strong></a> &nbsp;&bull;&nbsp;
    <a href="https://ukisai.com/products/swift"><strong>Learn more</strong></a> &nbsp;&bull;&nbsp;
    <a href="#basalt-packs"><strong>Basalt</strong></a> &nbsp;&bull;&nbsp;
    <a href="https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B"><strong>BF16</strong></a> &nbsp;&bull;&nbsp;
    <a href="https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-GGUF"><strong>GGUF</strong></a> &nbsp;&bull;&nbsp;
    <a href="#license-and-access"><strong>Apache 2.0</strong></a>
  </div>
</div>

# Swift Qwen4-35B-A3B — Basalt

Swift Qwen4-35B-A3B is UkisAI's reasoning-efficient derivative of [Qwen4-35B-A3B](https://huggingface.co/Qwen/Qwen4-35B-A3B),
using **54.2% fewer thinking tokens** (median on Terminal-Bench 2.1; **48.2% fewer mean**) while **beating the base model** across coding, math, instruction following, and agentic benchmarks (**~+7.0pp** on Terminal-Bench 2.1, **+7.1pp** on LiveCodeBench, **+1.3pp** on AIME 2026, **+1.2pp** on DeepSWE v1.1).

## Live demo

<div align="center">
<video controls autoplay muted loop style="width:100%;max-width:960px;border-radius:16px;">
  <source src="https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B/resolve/main/swift-qwen4-demo-7x.mp4" type="video/mp4">
  Your browser does not support the video tag.
</video>
<p><em>Head-to-head on an AIME 2026 problem.</em></p>
</div>

## Basalt packs

Self-contained [Basalt](https://basalt.jgulfo.com/) model files for NVIDIA Blackwell GPUs (`sm_120`), built from [`ukisai/Swift-Qwen4-35B-A3B`](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B) (BF16) and [`RadixArk/Qwen4-35B-A3B-Dflash2`](https://huggingface.co/RadixArk/Qwen4-35B-A3B-Dflash2). Each file bundles the weights, tokenizer & chat protocol, vision tower, the model's MTP drafter + draft vocabulary, and RadixArk's DFlash 2 block drafter.

| File | Size | Experts | Dense | n-gram table (PLE) | SHA-256 |
| --- | --- | --- | --- | --- | --- |
| `Swift-Qwen4-35B-A3B-NVFP4.basalt` | 34.4 GB (32.02 GiB) | NVFP4, calibrated (GPTQ error feedback) | int8 rows | IQ4_NL | `e8b3afdd3494e4b6230fe15e627bda6fdac972787de7110701f55f3fce307052` |
| `Swift-Qwen4-35B-A3B-MXFP8.basalt` | 61.9 GB (57.62 GiB) | MXFP8 | Q8_0 | Q8_0 | `e63289a3008ed4ee77f5a5d02fbae556090c5c09cb767a8c214bf11105a5427a` |

- `Swift-Qwen4-35B-A3B-NVFP4.basalt` (Basalt 0.7.0+): calibrated over 2,600 conversations / 1.74M tokens (`HuggingFaceTB/smoltalk`, non-English `CohereForAI/aya_dataset`, `bigcode/self-oss-instruct-sc2-exec-filter-50k`) with weighted UE4M3 scales + GPTQ error feedback, int8 dense & output head, FP8 hyper-connections, IQ4_NL n-gram table, MTP + DFlash 2 drafters, and BF16 vision tower. Fits all experts on a 32 GB Blackwell card (16 GB cards keep remaining experts in RAM).
- `Swift-Qwen4-35B-A3B-MXFP8.basalt` (Basalt 0.7.2+): 8-bit pack for larger-VRAM cards (a 96 GB card holds every expert).

### Basalt Quality Suite KLD (NVFP4 vs Swift BF16)

Measured with `bin/basalt-bench --quality` on an RTX PRO 6000 Blackwell (`--kv int8 --spec 0 --ple-io ram --max-context 5120`, 2,000 conversation-bootstrap resamples) over all 410 conversations (`<= 5120` tokens, 201,448 assistant tokens) of `jesdga/basalt-quality-v2`, scored against `ukisai/Swift-Qwen4-35B-A3B` (BF16 in vLLM):

| Metric | `Swift-Qwen4-35B-A3B-NVFP4.basalt` |
| --- | ---: |
| **KLD mean** | **0.06564 ± 0.00346** |
| **KLD median / p99** | `0.000526` / `1.067` |
| **Top-1 agreement** | **93.71 ± 0.26%** |
| **PPL ratio** | **1.0457 ± 0.0025** |

### Run with Basalt

~~~bash
hf download ukisai/Swift-Qwen4-35B-A3B-Basalt Swift-Qwen4-35B-A3B-NVFP4.basalt --local-dir models
bin/basalt serve models/Swift-Qwen4-35B-A3B-NVFP4.basalt --kv int8 --ple-io ram
~~~

For the 8-bit pack, download `Swift-Qwen4-35B-A3B-MXFP8.basalt` instead.

## Training approach

We made Swift Qwen4-35B-A3B efficient by **figuring out which high-entropy tokens were linked to pathological overthinking** and penalizing them **without** rewarding shorter reasoning length directly.

This release combines [contextual on-policy distillation](https://arxiv.org/pdf/2608.07935) with [adaptive entropy-sparing](https://arxiv.org/pdf/2611.11901v1) for efficient reasoning.

On top of that this time around, we introduced module-decoupled on-policy distillation tailored to Qwen4's hybrid-attention MoE architecture. This means that in the routed MoE/MLP blocks we push for aggressive token reduction and math/coding gains, while anchoring the attention layers with the base KL to preserve and lift long-horizon agentic accuracy.

## Evaluation scope

> All results below compare the Qwen4-35B-A3B base with Swift Qwen4-35B-A3B. Both models use the same saved [evaluation protocols](https://github.com/UkisAI/Benchmark_configs), and single-turn scores are averages over five seeds (0–4) per model.

## Benchmarks

<style>
.swift15-table { width:100%; table-layout:fixed; border-collapse:separate; border-spacing:0; overflow:hidden; border:1px solid #27344A; border-radius:20px; background:#0D111B; font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif; font-size:14px; color:#BFBDBD; }
.swift15-table th { padding:8px 8px; text-align:center; font-weight:700; color:#AEB5C7; background:#0D111B; border-right:1px solid #27344A; border-bottom:1px solid #27344A; }
.swift15-table td { padding:8px 8px; text-align:center; color:#BFBDBD; background:#0D111B; border-right:1px solid #27344A; border-bottom:1px solid #27344A; vertical-align:middle; overflow-wrap:break-word; }
.swift15-table tr > :last-child { border-right:0; }
.swift15-table tbody tr:last-child td { border-bottom:0; }
.swift15-table .benchmark-heading { color:#B7BDCD; background:#0D111B; border-bottom:3px solid #7D45B5; }
.swift15-table .score-heading { color:#F0C5FF; background:#52239E; border-bottom:3px solid #7D45B5; }
.swift15-table .tokens-heading, .swift15-table .median-heading { color:#D4E8FF; background:#304FC2; border-bottom:3px solid #5687E6; }
.swift15-table .change-heading { color:#61B9FF; background:#101D2D; border-bottom:3px solid #5687E6; }
.swift15-table .change { color:#61B9FF; background:#101D2D; font-weight:700; }
.swift15-table .gain { color:#DDA8FF; background:#171127; font-weight:700; }
.swift15-table .model { padding-left:18px; text-align:left; color:#FFFFFF; font-weight:600; }
.swift15-table strong { color:#FFFFFF; }
.swift15-table .section { padding:8px 18px; text-align:left; color:#B489FF; background:#2A2541; font-weight:700; letter-spacing:.08em; text-transform:uppercase; border-top:1px solid #3A3159; border-bottom:1px solid #3A3159; }
.swift15-table .swift15 { background:#171127; }
.swift15-table thead tr:nth-child(2) .swift15 { color:#D3A0FF; }
.swift15-table .detail { color:#8C94A8; font-size:12px; font-weight:500; }
.swift15-table.swift15-compact { display:table !important; width:100% !important; table-layout:fixed !important; }

@media (max-width: 640px) {
  .swift15-table { display:block !important; width:100% !important; max-width:100%; overflow-x:auto !important; -webkit-overflow-scrolling:touch; table-layout:auto !important; }
  .swift15-table th, .swift15-table td { min-width:104px; }
  .swift15-table th:first-child, .swift15-table td:first-child { min-width:170px; }
}
</style>

<table class="swift15-table">
  <thead>
    <tr>
      <th class="benchmark-heading" rowspan="2" style="width:32%;text-align:left;padding-left:18px;vertical-align:bottom;">Benchmark</th>
      <th class="score-heading" colspan="2">Score</th>
      <th class="tokens-heading" colspan="3">Mean tokens</th>
      <th class="median-heading">Median tokens</th>
    </tr>
    <tr>
      <th>Base</th>
      <th class="swift15">Swift</th>
      <th>Base</th>
      <th class="swift15">Swift</th>
      <th class="change-heading">Reduction</th>
      <th class="change-heading">Reduction</th>
    </tr>
  </thead>
  <tbody>
    <tr><td class="section" colspan="7">Agentic coding</td></tr>
    <tr><td class="model">Terminal-Bench 2.1*</td><td>70.11%</td><td class="swift15"><strong>~77.12%</strong></td><td>64,977</td><td class="swift15">33,687</td><td class="change">&#8595; 48.2%</td><td class="change">&#8595; 54.2%</td></tr>
    <tr><td class="model">DeepSWE v1.1*</td><td>52.21%</td><td class="swift15"><strong>53.39%</strong></td><td>62,035</td><td class="swift15">46,221</td><td class="change">&#8595; 25.5%</td><td class="change">&#8595; 28.3%</td></tr>
    <tr><td class="section" colspan="7">General reasoning</td></tr>
    <tr><td class="model">GPQA-Diamond</td><td>87.07%</td><td class="swift15"><strong>87.17%</strong></td><td>7,702</td><td class="swift15">5,702</td><td class="change">&#8595; 26.0%</td><td class="change">&#8595; 31.3%</td></tr>
    <tr><td class="model">MMLU-Pro</td><td><strong>84.91%</strong></td><td class="swift15">84.48%</td><td>1,120</td><td class="swift15">751</td><td class="change">&#8595; 32.9%</td><td class="change">&#8595; 21.1%</td></tr>
    <tr><td class="model">C-Eval</td><td>91.77%</td><td class="swift15"><strong>92.20%</strong></td><td>803</td><td class="swift15">579</td><td class="change">&#8595; 27.9%</td><td class="change">&#8595; 21.4%</td></tr>
    <tr><td class="model">IFBench</td><td>43.80%</td><td class="swift15"><strong>44.60%</strong></td><td>9,470</td><td class="swift15">5,820</td><td class="change">&#8595; 38.5%</td><td class="change">&#8595; 29.2%</td></tr>
    <tr><td class="section" colspan="7">Mathematics</td></tr>
    <tr><td class="model">AIME 2026</td><td>94.00%</td><td class="swift15"><strong>95.33%</strong></td><td>19,591</td><td class="swift15">13,586</td><td class="change">&#8595; 30.6%</td><td class="change">&#8595; 21.5%</td></tr>
    <tr><td class="section" colspan="7">Coding</td></tr>
    <tr><td class="model">LiveCodeBench</td><td>65.03%</td><td class="swift15"><strong>72.16%</strong></td><td>11,261</td><td class="swift15">6,699</td><td class="change">&#8595; 40.5%</td><td class="change">&#8595; 35.1%</td></tr>
  </tbody>
</table>

<p><strong>* Note:</strong> Qwen benchmarked Qwen4-35B-A3B on agent tasks with its full 1M-token context window. We consider that unrealistic for local use, so we ran both models at token budgets most people can actually run: 200,000 tokens for Terminal-Bench 2.1 and 262,144 tokens for DeepSWE v1.1.</p>

<details>
<summary><strong>How to reproduce</strong></summary>

<p style="font-size:13px;line-height:1.5;margin:8px 0;"><strong>Serving:</strong> BF16 &middot; vLLM (<code>vllm/vllm-openai:qwen4</code>) &middot; context 262,144 &middot; <code>reasoning_effort="xhigh"</code>.<br>
<strong>Sampling:</strong> temperature 1.0 &middot; top_p 0.95 &middot; top_k 20 &middot; min_p 0.0 &middot; presence_penalty 0 &middot; repetition_penalty 1.0.<br>
<strong>Benchmarks:</strong> single-turn benchmarks averaged over five seeds (0&ndash;4) per model, same caps and scorer for base and Swift.</p>

<table style="display:table;width:100%;border-collapse:collapse;font-size:13px;line-height:1.3;margin:8px 0;">
  <thead><tr><th style="padding:4px 8px;text-align:left;">Benchmark</th><th style="padding:4px 8px;text-align:right;">Runs</th><th style="padding:4px 8px;text-align:right;">Output cap</th></tr></thead>
  <tbody>
    <tr><td style="padding:3px 8px;">Terminal-Bench 2.1</td><td style="padding:3px 8px;text-align:right;">5 per task</td><td style="padding:3px 8px;text-align:right;">200,000 / trial, context 262,144; thinking tokens per trial (all agent turns)</td></tr>
    <tr><td style="padding:3px 8px;">DeepSWE v1.1</td><td style="padding:3px 8px;text-align:right;">3 per task</td><td style="padding:3px 8px;text-align:right;">Agent/task limits, context 262,144; thinking tokens per trial (all agent turns)</td></tr>
    <tr><td style="padding:3px 8px;">GPQA-Diamond</td><td style="padding:3px 8px;text-align:right;">5</td><td style="padding:3px 8px;text-align:right;">100,000</td></tr>
    <tr><td style="padding:3px 8px;">MMLU-Pro</td><td style="padding:3px 8px;text-align:right;">5</td><td style="padding:3px 8px;text-align:right;">100,000</td></tr>
    <tr><td style="padding:3px 8px;">C-Eval</td><td style="padding:3px 8px;text-align:right;">5</td><td style="padding:3px 8px;text-align:right;">16,384</td></tr>
    <tr><td style="padding:3px 8px;">IFBench</td><td style="padding:3px 8px;text-align:right;">5</td><td style="padding:3px 8px;text-align:right;">81,920</td></tr>
    <tr><td style="padding:3px 8px;">AIME 2026</td><td style="padding:3px 8px;text-align:right;">5</td><td style="padding:3px 8px;text-align:right;">250,000</td></tr>
    <tr><td style="padding:3px 8px;">LiveCodeBench</td><td style="padding:3px 8px;text-align:right;">3 (paired)</td><td style="padding:3px 8px;text-align:right;">32,768</td></tr>
  </tbody>
</table>

</details>

## Efficiency across reasoning efforts

Swift Qwen4-35B-A3B was benchmarked, trained and made to be used at `xhigh` reasoning effort.

Qwen4-35B-A3B's reasoning effort setting lets users choose how much the model thinks.
For Swift Qwen4-35B-A3B to be useful across these settings, it needs to reduce thinking while
keeping accuracy close to the base.

<table class="swift15-table">
  <thead>
    <tr>
      <th class="benchmark-heading" rowspan="2" style="width:32%;text-align:left;padding-left:18px;vertical-align:bottom;">Reasoning effort</th>
      <th class="score-heading" colspan="2">Score</th>
      <th class="tokens-heading" colspan="3">Mean tokens</th>
      <th class="median-heading">Median tokens</th>
    </tr>
    <tr>
      <th>Base</th>
      <th class="swift15">Swift</th>
      <th>Base</th>
      <th class="swift15">Swift</th>
      <th class="change-heading">Reduction</th>
      <th class="change-heading">Reduction</th>
    </tr>
  </thead>
  <tbody>
    <tr><td class="section" colspan="7">GPQA-Diamond</td></tr>
    <tr><td class="model">Xhigh</td><td>87.07%</td><td class="swift15"><strong>87.17%</strong></td><td>7,702</td><td class="swift15">5,702</td><td class="change">&#8595; 26.0%</td><td class="change">&#8595; 31.3%</td></tr>
    <tr><td class="model">Low</td><td><strong>84.24%</strong></td><td class="swift15">82.22%</td><td>5,827</td><td class="swift15">3,054</td><td class="change">&#8595; 47.6%</td><td class="change">&#8595; 25.3%</td></tr>
    <tr><td class="section" colspan="7">AIME 2026</td></tr>
    <tr><td class="model">Xhigh</td><td>94.00%</td><td class="swift15"><strong>95.33%</strong></td><td>19,591</td><td class="swift15">13,586</td><td class="change">&#8595; 30.6%</td><td class="change">&#8595; 21.5%</td></tr>
    <tr><td class="model">Low</td><td>92.00%</td><td class="swift15"><strong>92.67%</strong></td><td>17,290</td><td class="swift15">14,976</td><td class="change">&#8595; 13.4%</td><td class="change">&#8595; 24.5%</td></tr>
  </tbody>
</table>

## Quantized models

5-seed GPQA-Diamond (`xhigh` reasoning effort, 100k output cap, 0 errors):

<table class="swift15-table">
  <thead>
    <tr>
      <th class="benchmark-heading" style="width:28%;text-align:left;padding-left:18px;">Quant</th>
      <th class="score-heading">Size</th>
      <th class="score-heading">GPQA-Diamond</th>
      <th class="tokens-heading">Mean tokens</th>
      <th class="median-heading">Median tokens</th>
    </tr>
  </thead>
  <tbody>
    <tr><td class="model">BF16 (reference)</td><td>105.1 GiB</td><td class="swift15"><strong>87.17%</strong></td><td>5,702</td><td>980</td></tr>
    <tr><td class="model">GGUF Q8_0 (llama.cpp)</td><td>55.9 GiB</td><td class="swift15"><strong>85.96%</strong></td><td>5,650</td><td>1,026</td></tr>
    <tr><td class="model">GGUF Q4_K_M (llama.cpp)</td><td>33.6 GiB</td><td class="swift15"><strong>83.94%</strong></td><td>5,903</td><td>1,043</td></tr>
  </tbody>
</table>


- **GGUF (llama.cpp):** [ukisai/Swift-Qwen4-35B-A3B-GGUF](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-GGUF)
- **GSQ-RCO GGUF (llama.cpp):** [ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF)
- **MLX 8-bit (Apple Silicon):** [ukisai/Swift-Qwen4-35B-A3B-MLX-8bit](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-MLX-8bit)
- **MLX 6-bit (Apple Silicon):** [ukisai/Swift-Qwen4-35B-A3B-MLX-6bit](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-MLX-6bit)
- **MLX 4-bit (Apple Silicon):** [ukisai/Swift-Qwen4-35B-A3B-MLX-4bit](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-MLX-4bit)

## How to use

### vLLM

~~~bash
export VLLM_USE_RUST_FRONTEND=1
vllm serve ukisai/Swift-Qwen4-35B-A3B \
  --trust-remote-code \
  --enable-prefix-caching \
  --tensor-parallel-size 1 \
  --max-model-len 262144 \
  --reasoning-parser qwen4 \
  --enable-auto-tool-choice \
  --tool-call-parser qwen4 \
  --default-chat-template-kwargs '{"reasoning_effort": "xhigh"}' \
  --port 8000
~~~

Adjust tensor parallelism and context length to your GPU memory. See the base model's
[vLLM recipe](https://recipes.vllm.ai/Qwen/Qwen4-35B-A3B) and
[SGLang cookbook](https://docs.sglang.io/cookbook/autoregressive/Qwen/Qwen4-35B-A3B)
for installation and hardware-specific settings.

### Optional MTP decoding

The published weights include the base model's MTP head. To enable self-speculative
decoding in vLLM, append:

~~~bash
--speculative-config '{"method":"mtp","num_speculative_tokens":3,"index_share_for_mtp_iteration":true}'
~~~

## License and access

Swift Qwen4-35B-A3B is a derivative of [Qwen4-35B-A3B](https://huggingface.co/Qwen/Qwen4-35B-A3B) (Copyright 2026 Alibaba Cloud) and is licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Citation

~~~bibtex
@misc{swift-qwen4-35b-a3b,
  title  = {Swift Qwen4-35B-A3B},
  author = {UkisAI},
  year   = {2026},
  url    = {https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B}
}
~~~
