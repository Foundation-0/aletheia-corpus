---
license: apache-2.0
license_link: https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF/blob/main/LICENSE-APACHE-2.0
library_name: gguf
pipeline_tag: image-text-to-text
base_model: ukisai/Swift-Qwen4-35B-A3B
base_model_relation: quantized
tags:
- gguf
- llama.cpp
- qwen4
- moe
- swift
- gsq
- rco
- quantization
- mixed-precision
- reasoning
- efficient-thinking
- token-efficient
- post-training
- agentic
- terminal-bench
---

<div align="center">
  <a href="https://ukisai.com"><img src="ukisai-banner.png" alt="UkisAI" style="width:100%;max-width:100%;height:auto;display:block;margin-bottom:0.6em;" /></a>
  <div style="display:flex;flex-wrap:wrap;justify-content:center;gap:0.6em;margin-bottom:1em;">
    <a href="https://ukisai.com"><strong>Website</strong></a> &nbsp;&bull;&nbsp;
    <a href="https://ukisai.com/products/swift"><strong>Learn more</strong></a> &nbsp;&bull;&nbsp;
    <a href="https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B"><strong>Safetensors</strong></a> &nbsp;&bull;&nbsp;
    <a href="https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF"><strong>GSQ-RCO</strong></a> &nbsp;&bull;&nbsp;
    <a href="#license-and-access"><strong>License</strong></a>
  </div>
</div>

# Swift Qwen4-35B-A3B — GSQ-RCO

**GSQ-RCO GGUF.** Compact, mixed-precision GGUF quantizations of [Swift Qwen4-35B-A3B](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B), built on the per-tensor allocations and the unchanged GSQ-RCO tensors of [ISTA-DASLab's GSQ-RCO release](https://huggingface.co/ISTA-DASLab/Qwen4-35B-A3B-GSQ-RCO-GGUF).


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

## GSQ-RCO quantizations

Each tier ships as a complete 2-file split GGUF ready for plug-and-play use in `llama.cpp`, `llama-server -hf`, LM Studio, and Unsloth Desktop:

- **Shard 1 (`-00001-of-00002.gguf`)** — mixed-precision GSQ-RCO model weights (13.39–16.61 GB).
- **Shard 2 (`-00002-of-00002.gguf`)** — bundled lossless `BF16` Qwen4-35B-A3B per-layer n-gram table (40.96 GB, 0 VRAM, memory-mapped from SSD, matching ISTA-DASLab's GSQ-RCO calibration).

Sizes are decimal GB; runtime memory also includes the context cache and compute buffers. Tier names denote mixed-precision allocation profiles, not a uniform type for every tensor.

| Tier | bpw | On GPU | Shard 1 (weights) | Shard 2 (n-gram BF16) | Total disk | WikiText-2 KLD ↓ | Code+Math+STEM KLD ↓ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **IQ3_S** | 3.50 | 15.11 GB | [16.61 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_S-00001-of-00002.gguf) | [40.96 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_S-00002-of-00002.gguf) | 57.57 GB | **0.1157 ± 0.0017** | **0.0708 ± 0.0019** |
| **IQ3_XXS** | 3.25 | 14.03 GB | [15.54 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_XXS-00001-of-00002.gguf) | [40.96 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_XXS-00002-of-00002.gguf) | 56.50 GB | 0.1451 ± 0.0021 | 0.0891 ± 0.0024 |
| **Q2_K_XL** | 3.00 | 12.96 GB | [14.46 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-Q2_K_XL-00001-of-00002.gguf) | [40.96 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-Q2_K_XL-00002-of-00002.gguf) | 55.42 GB | 0.1882 ± 0.0027 | 0.1107 ± 0.0027 |
| **IQ2_S** | 2.75 | 11.88 GB | [13.39 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-IQ2_S-00001-of-00002.gguf) | [40.96 GB](Swift-Qwen4-35B-A3B-GSQ-RCO-IQ2_S-00002-of-00002.gguf) | 54.35 GB | 0.2488 ± 0.0033 | 0.1432 ± 0.0032 |

**On GPU** is what llama.cpp places in VRAM with `-ngl 99` (the model weights excluding the 1.02 GB BF16 token embedding in system memory and the 0.49 GB MTP layer, which loads only when speculative decoding is enabled). The n-gram table is memory-mapped from SSD by llama.cpp and takes no VRAM.

**Optional standalone n-gram tables (`ngram/`):** Stored with the `.gguf_file` extension so GGUF model pickers and LM Studio do not list them as standalone models:
- [`ngram/Qwen4-35B-A3B-ngram-BF16.gguf_file`](ngram/Qwen4-35B-A3B-ngram-BF16.gguf_file) — 40.96 GB, lossless BF16 n-gram table (identical to the bundled `-00002-of-00002.gguf` shard; useful for sharing one copy across multiple tiers via `--ple` or symlinking).
- [`ngram/Qwen4-35B-A3B-ngram-Q8_0.gguf_file`](ngram/Qwen4-35B-A3B-ngram-Q8_0.gguf_file) — 21.76 GB, half-size `Q8_0` n-gram table for tighter disk budgets (pass via `--ple` or rename to `-00002-of-00002.gguf`).
- Smaller `Q5_1` (15.36 GB) and `IQ4_NL` (11.52 GB) tables are also available in [ukisai/Swift-Qwen4-35B-A3B-GGUF](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B-GGUF/tree/main/engram) for `--ple`, though BF16 (or Q8_0 if disk-limited) is recommended for GSQ-RCO.

The vision tower is unchanged from base, so this repo ships the base vision projector, [mmproj-Qwen4-35B-A3B-BF16.gguf](mmproj-Qwen4-35B-A3B-BF16.gguf) (0.90 GB), required for image input.

Exact file identities are recorded in [SHA256SUMS](SHA256SUMS).

### KL divergence & n-gram precision verification

KLD measures the divergence of the quantized model's next-token distribution from **Swift Qwen4-35B-A3B BF16** (with lossless BF16 n-gram); lower is better. All measurements use `llama.cpp` `llama-perplexity --kl-divergence` (100 chunks, `c=512`) on both **WikiText-2** (`wiki.test.raw`) and a **Code + Math + STEM** mix (`MBPP` + `GSM8K` + `ARC-Challenge`). We bundle lossless `BF16` by default so there is zero n-gram quantization error and zero VRAM penalty; on tight SSDs, swapping to `Q8_0` via `--ple` saves 19.2 GB of disk space with statistically indistinguishable KLD on 2.75–3.50 bpw GSQ-RCO weights.

**WikiText-2 KLD ↓ (100 chunks, c=512, vs Swift BF16):**

| Tier | BF16 (40.96 GB, bundled) | Q8_0 (21.76 GB) | Q5_1 (15.36 GB) | IQ4_NL (11.52 GB) |
| --- | ---: | ---: | ---: | ---: |
| **IQ3_S** | **0.1157 ± 0.0017** | 0.1152 ± 0.0017 | 0.1158 ± 0.0017 | 0.1172 ± 0.0018 |
| **IQ3_XXS** | **0.1451 ± 0.0021** | 0.1447 ± 0.0021 | 0.1442 ± 0.0021 | 0.1456 ± 0.0021 |
| **Q2_K_XL** | **0.1882 ± 0.0027** | 0.1886 ± 0.0026 | 0.1891 ± 0.0027 | 0.1900 ± 0.0027 |
| **IQ2_S** | **0.2488 ± 0.0033** | 0.2485 ± 0.0033 | 0.2494 ± 0.0033 | 0.2491 ± 0.0033 |

**Code (MBPP) + Math (GSM8K) + STEM (ARC-Challenge) KLD ↓ (100 chunks, c=512, vs Swift BF16):**

| Tier | BF16 (40.96 GB, bundled) | Q8_0 (21.76 GB) | Q5_1 (15.36 GB) | IQ4_NL (11.52 GB) |
| --- | ---: | ---: | ---: | ---: |
| **IQ3_S** | **0.0708 ± 0.0019** | 0.0698 ± 0.0019 | 0.0716 ± 0.0019 | 0.0726 ± 0.0019 |
| **IQ3_XXS** | **0.0891 ± 0.0024** | 0.0883 ± 0.0023 | 0.0895 ± 0.0023 | 0.0915 ± 0.0025 |
| **Q2_K_XL** | **0.1107 ± 0.0027** | 0.1093 ± 0.0026 | 0.1107 ± 0.0027 | 0.1115 ± 0.0028 |
| **IQ2_S** | **0.1432 ± 0.0032** | 0.1432 ± 0.0033 | 0.1454 ± 0.0033 | 0.1436 ± 0.0032 |

## How to use

Use a llama.cpp build that supports Qwen4 ([ggml-org/llama.cpp#33626](https://github.com/ggml-org/llama.cpp/pull/33626) or newer).

### Quick start (`llama-server -hf`)

```bash
llama-server -hf ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF:IQ3_XXS \
  --jinja -fa on -ngl 99 -c 32768 \
  --reasoning-effort xhigh --port 8000
```

### Manual download (`hf download`)

```bash
# Downloads both shard 1 (weights) and shard 2 (bundled lossless BF16 n-gram table)
hf download ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF \
  --include "*IQ3_XXS*.gguf" --local-dir .

llama-server -m Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_XXS-00001-of-00002.gguf \
  --jinja -fa on -ngl 99 -c 32768 \
  --reasoning-effort xhigh --port 8000
```

### Smaller disk footprint: `Q8_0` n-gram table via `--ple`

If you want to save 19.2 GB of disk space and download time, download shard 1 only plus `ngram/Qwen4-35B-A3B-ngram-Q8_0.gguf_file` (21.76 GB) and pass `--ple`:

```bash
hf download ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF \
  --include "*IQ3_XXS-00001-of-00002.gguf" "ngram/*Q8_0*" --local-dir .

llama-server -m Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_XXS-00001-of-00002.gguf \
  --ple ngram/Qwen4-35B-A3B-ngram-Q8_0.gguf_file \
  --jinja -fa on -ngl 99 -c 32768 \
  --reasoning-effort xhigh --port 8000
```

Both `ngram/*.gguf_file` tables already carry `split.no=1, split.count=2` headers, so you can also symlink or rename either one to `Swift-Qwen4-35B-A3B-GSQ-RCO-<TIER>-00002-of-00002.gguf` if you want to share one table across multiple tiers.

The GGUFs embed the Qwen4 chat template and recommended thinking-mode sampling defaults (temperature 1.0, top-p 0.95, top-k 20). Reasoning effort accepts `xhigh`, `high`, `low` or `off` (default `high`).

### Images

Download the shipped vision projector and pass it with `--mmproj`:

```bash
hf download ukisai/Swift-Qwen4-35B-A3B-GSQ-RCO-GGUF \
  --include "mmproj-*" --local-dir .

llama-server -m Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_XXS-00001-of-00002.gguf \
  --mmproj mmproj-Qwen4-35B-A3B-BF16.gguf \
  --jinja -fa on -ngl 99 --reasoning-effort xhigh --port 8000
```
With `llama-mtmd-cli`, also pass `--jinja`.

### Speculative decoding

Every build includes the base model's updated multi-token prediction (MTP) layer (`blk.40`, quantized to Q4_K, 0.49 GB; unchanged from ISTA's release). To enable MTP self-speculative decoding in llama.cpp:

```bash
llama-server -m Swift-Qwen4-35B-A3B-GSQ-RCO-IQ3_XXS-00001-of-00002.gguf \
  --jinja -fa on -ngl 99 --reasoning-effort xhigh \
  --spec-type draft-mtp --spec-draft-n-max 3
```
Without `--spec-type draft-mtp`, the MTP layer is not loaded into VRAM.

## Quantization procedure

1. Reuse the published ISTA GSQ-RCO per-tensor allocation for each matching Qwen4-35B-A3B tier (`IQ3_S`, `IQ3_XXS`, `Q2_K_XL`, `IQ2_S`).
2. Quantize Swift Qwen4-35B-A3B BF16 weights with a Swift importance matrix and the exact ISTA per-tensor allocation across all 911 shard-1 tensors.
3. Keep the Swift-quantized bytes only for the 100 GGUF attention tensors that differ from Qwen4-35B-A3B (linear-attention `attn_qkv_gate` and `ssm_out` across the 30 Gated DeltaNet layers, and `attn_q`, `attn_k`, `attn_v`, `attn_output` across the 10 sparse-attention layers); copy the remaining 811 unchanged tensors (including `token_embd.weight`, routed and shared experts, `output.weight`, and the `blk.40` MTP layer) byte for byte from the matching ISTA GSQ-RCO file. Every output file is verified tensor by tensor with zero byte mismatches.
4. Record exact file SHA-256 checksums and run development KLD verification against Swift Qwen4-35B-A3B BF16.

This release reuses ISTA's allocation search results; it does not claim a new RCO search on Swift. Per-tensor assignments for all four tiers are in [tensor-allocation/](tensor-allocation/).

## Methods

GSQ and RCO were developed by the Deep Algorithms and Systems Lab at the Institute of Science and Technology Austria. This Swift adaptation is by UkisAI.

- **GSQ:** [paper](https://arxiv.org/abs/2604.18556) · [code](https://github.com/IST-DASLab/GSQ)
- **RCO:** [paper](https://arxiv.org/abs/2605.00649) · [code](https://github.com/IST-DASLab/RCO)
- **GGUF runtime and conversion:** [llama.cpp](https://github.com/ggml-org/llama.cpp)

## License and access

Swift Qwen4-35B-A3B is a derivative of [Qwen4-35B-A3B](https://huggingface.co/Qwen/Qwen4-35B-A3B) (Copyright 2026 Alibaba Cloud) and is licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
## Citation

```bibtex
@misc{swift-qwen4-35b-a3b,
  title  = {Swift Qwen4-35B-A3B},
  author = {UkisAI},
  year   = {2026},
  url    = {https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B}
}
@article{gsq2026,
  title  = {GSQ: Highly-Accurate Low-Precision Scalar Quantization for LLMs via Gumbel-Softmax Sampling},
  author = {Dadgarnia, Alireza and Tabesh, Soroush and Nikdan, Mahdi and Helcig, Michael and Kurtic, Eldar and Kleinegger, Maximilian and Alistarh, Dan},
  journal= {arXiv preprint arXiv:2604.18556},
  year   = {2026}
}
@article{rco2026,
  title  = {Model Compression with Exact Budget Constraints via Riemannian Manifolds},
  author = {Helcig, Michael and Alistarh, Dan},
  journal= {arXiv preprint arXiv:2605.00649},
  year   = {2026}
}
```

<div align="center">
<sub>Swift model by <b>UkisAI</b> &middot; GSQ-RCO quantization by <a href="https://github.com/IST-DASLab">IST-DASLab</a>, Institute of Science and Technology Austria</sub>
</div>
