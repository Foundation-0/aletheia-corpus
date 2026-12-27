---
library_name: custom-cuda
license: other
license_name: openmdw-1.1
license_link: https://openmdw.ai/license/1-1/
base_model: nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16
base_model_relation: quantized
pipeline_tag: text-generation
language:
  - en
tags:
  - dory2
  - spheremap
  - quantized
  - safetensors
  - hadamard
  - custom_code
---

<p align="center">
  <a href="https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16">NVIDIA base model</a> ·
  <a href="https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-v2">CrystalSpec v2</a> ·
  <a href="./LICENSE">Model license</a>
</p>

# Dory 2.0 4B SphereMap v2 Tier 1 · ANE and Ampere layout

This checkpoint packs NVIDIA Dory 2.0 4B for local text generation. Its shared recurrent block runs four times by default. The weights stay packed between calls, and the loader decodes one projection at a time to BF16.

## Model and format

Tier 1 uses a 16-value SphereMap S63 codebook and packs two indices per byte. A 64-point Hadamard transform spreads large values across each group before quantisation in 208 mixer projections. The 23 MLP down projections stay in their original coordinates.

| Property | Value |
| --- | --- |
| NVIDIA revision | `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be` |
| Logical parameters | 4,116,202,816 across 774 tensors |
| Mixer weights | 3,144,548,352 in 231 projections · SphereMap S63 LUT4 · 4.25 bits per weight including scales |
| Embedding and output projection | 805,306,368 weights · signed 8-bit values · 8.25 bits per weight including scales |
| Preserved weights | 166,348,096 parameters across 541 BF16 tensors |
| Packed payload | 2,833,709,728 bytes · 2.639 GiB |
| CrystalSpec v2 payload | 3,266,815,232 bytes · 413.04 MiB larger |
| Original BF16 tensor payload | 8,232,405,632 bytes |
| Checkpoint file | 2,833,826,480 bytes |
| Checkpoint SHA-256 | `3e774a3fd1aaa45c329df690f08748588bcf9820853502697eec2cec049b5957` |
| Quantised tensor SQNR | 20.5660 / 19.5920 dB mean / minimum |

SQNR measures the weight signal relative to quantisation error. The manifest reports one value per quantised tensor. A uniform-weight test favoured uniform INT4 over both layouts. Gains on sampled Dory weights depend on the weight distribution.

<details>
<summary>Fixed-point bounds for ANE</summary>

The certificate tests the base model's 23 down projections against the signed Q15.16 accumulator limit of 32,768. At a spike amplitude of 160, the worst row bound was 71,724.36. Sending the two largest activation coordinates to a separate FP32 sum lowered the worst bound to 10,758.73 under the stated bulk amplitude of 24. The certificate records zero exceedances after the split.

See [the certificate](./ane_q15_16_certificate.json) for assumptions and row bounds.

</details>

## RTX 3080 comparison

The offline run scores the next token in four original evaluation passages. It adds Dory's BOS token (ID 1), resets state between passages and pools loss over scored tokens before taking the exponential. The same tokens and four-loop budget apply to both tiers and CrystalSpec v2. The BF16 source weighs 7.667 GiB before runtime allocations.

CrystalSpec v2 includes a merged adaptation, so its results compare complete checkpoints.

The greedy test completes one arithmetic prompt, one Python function and one prose opening. Its screen checks the expected number, the first line of code and basic word diversity. The recorded continuations support qualitative review. [Evaluation protocol](./eval_protocol.json)

| Metric | RTX 3080, 8 GiB |
| --- | ---: |
| Tokens scored | [PENDING_GPU_EVAL] |
| Dory mean NLL (nats) | [PENDING_GPU_EVAL] |
| Dory perplexity | [PENDING_GPU_EVAL] |
| CrystalSpec v2 perplexity | [PENDING_GPU_EVAL] |
| Perplexity delta vs CrystalSpec v2 | [PENDING_GPU_EVAL] |
| Top-1 agreement with CrystalSpec v2 | [PENDING_GPU_EVAL] |
| KL from CrystalSpec v2 (nats/token) | [PENDING_GPU_EVAL] |
| Tier 1 / Tier 2 top-1 agreement | [PENDING_GPU_EVAL] |
| Tier 1 / Tier 2 logit RMSE | [PENDING_GPU_EVAL] |
| Greedy screen (math, code, prose) | [PENDING_GPU_EVAL] |
| Throughput including prompt prefill (tok/s) | [PENDING_GPU_EVAL] |
| Resident PyTorch allocation (MiB) | [PENDING_GPU_EVAL] |
| Peak PyTorch allocation (MiB) | [PENDING_GPU_EVAL] |
| Peak sampled board memory (MiB) | [PENDING_GPU_EVAL] |
| Non-finite logits | [PENDING_GPU_EVAL] |
| Board memory after worker exit (MiB) | [PENDING_GPU_EVAL] |

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

The sampler targets 100 Hz and integrates board power over greedy generation, including prefill. The denominator counts generated tokens, including an emitted stop token. The run receipt carries the actual sampling rate and clocks event mask.

| Quantity | Greedy generation |
| --- | ---: |
| NVML sampling rate (Hz) | [PENDING_GPU_EVAL] |
| Mean board power (W) | [PENDING_GPU_EVAL] |
| Energy per generated token (J/tok) | [PENDING_GPU_EVAL] |
| Generated tokens per joule (tok/J) | [PENDING_GPU_EVAL] |
| Run energy (Wh) | [PENDING_GPU_EVAL] |
| Peak GPU temperature (°C) | [PENDING_GPU_EVAL] |

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting started

```bash
hf download ahrazzle/Dory-2.0-4B-SphereMap-v2-ANE-SM86 --local-dir ./dory-spheremap
cd ./dory-spheremap
sha256sum -c SHA256SUMS
python3 -I -B dory_spheremap.py . --device cuda --prompt "The tide rose above"
```

The loader requires PyTorch, Transformers and safetensors. The CUDA path also requires Triton. Use `--device cpu` for the reference decoder. Use the custom loader to handle the packed layouts and tensor names.

<details>
<summary>Packed decoder and memory</summary>

The W8 embedding decodes only the token rows in use. The output head decodes 8,192 vocabulary rows at a time. The four-bit kernel reconstructs each group and applies the inverse transform where the layout requires it. The [loader](./dory_spheremap.py) includes the PyTorch reference and Triton kernel.

</details>

## Custom infrastructure and source repositories

| Component | Role | Source |
| --- | --- | --- |
| PyTorch | Tensor operations and BF16 projections | [pytorch/pytorch](https://github.com/pytorch/pytorch) |
| Transformers | Configuration and model interface | [huggingface/transformers](https://github.com/huggingface/transformers) |
| Triton | Projection decoder and Gated DeltaProduct recurrence | [triton-lang/triton](https://github.com/triton-lang/triton) |
| NVIDIA NeMo Automodel and vLLM | Architecture and runtime references | [NeMo Automodel](https://github.com/NVIDIA-NeMo/Automodel) · [vLLM](https://github.com/vllm-project/vllm) |

## Scope and license

The supplied CUDA loader evaluates the down projections in BF16 with an ordinary matrix multiply. The fixed-point certificate applies to a runtime that implements the two-coordinate split and respects its amplitude bounds. ANE execution, power and throughput remain unmeasured for this bundle.

The short English corpus and three examples cover local smoke testing. Longer contexts, instruction following and other workloads need separate evaluation. The NVIDIA weights retain the OpenMDW License Agreement, version 1.1. The [upstream notice](./NOTICE_UPSTREAM_LICENSE.txt) gives the origin and the Apache 2.0 terms for the configuration and modelling code.

## Citation

```bibtex
@misc{dory_spheremap_v2_tier1,
  title = {Dory 2.0 4B SphereMap v2, Tier 1},
  author = {Moissanite Labs and Foundation-0},
  year = {2026},
  url = {https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v2-ANE-SM86}
}
```
