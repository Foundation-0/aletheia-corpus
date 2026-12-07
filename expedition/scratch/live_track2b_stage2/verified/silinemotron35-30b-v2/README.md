---
license: other
license_name: openmdw-1.1
license_link: https://huggingface.co/nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16/blob/a9904d24bcc1d289a1950fa9d2b978c47cf903b9/LICENSE
base_model:
- nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliNemotron-3.5 30B-A3B v2 (`.slqw v5`)

This repository packages `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (pinned commit `a9904d24bcc1d289a1950fa9d2b978c47cf903b9`) into a single `.slqw v5` container built for 8 GiB Ampere GPUs and 31 GiB host memory. 23 Mamba-2 + 23 ReLU^2 MoE + 6 GQA hybrid; retains upstream OpenMDW-1.1 license verbatim.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (`a9904d24bcc1d289a1950fa9d2b978c47cf903b9`) |
| Archive file | `silinemotron35_30b_v2.slqw` (`8,828,064,384 B`) |
| Archive SHA-256 | `2d0beb8688abfe9beef598209b29632ab045340c260fea59300caffb50b1cae1` |
| Layers / Hidden / Vocab | `52` / `2688` / `131072` |
| Quantization codecs (Sens / MLP / MoE / LM head) | `E8_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` / `E8_H64` |
| Target context / KV mode | `65536` tokens / `nvfp4` |
| Inherited license | `other` (`openmdw-1.1`) |

## Getting Started

Pull the complete repository so `config.json`, checksums, and upstream license notice stay alongside the binary archive:

```bash
hf download ahrazzle/silinemotron35-30b-v2 --local-dir ./silinemotron35-30b-v2
sha256sum -c ./silinemotron35-30b-v2/SHA256SUMS
```

## Energy Efficiency & Power Profile

**Provisional Uncontrolled Telemetry (Not a Controlled Efficiency Claim).**

- Average GPU power: Not recorded (NVML telemetry absent)
- Energy per token: Not recorded (NVML telemetry absent)
- Tokens per joule: Not recorded (NVML telemetry absent)
- Run energy: Not recorded (NVML telemetry absent)
- Status: `UNCONTROLLED_LAPTOP_NOT_CLAIMED`

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Verification & Evaluation Scope

Stage-1 packing and Stage-2 standalone verification checked `.slqw v5` header routing metadata, payload CRC-32, `SHA256SUMS` file parity, and zero-shot dequantization SQNR against pinned upstream weights (`stage2_sqnr_receipt.json`, SHA-256 `51048195ccc3807607c5198d6c0537e3373f00fab45d0e29a21300fa902e2d56`). Across 4 checked tensors covering all active archive codecs (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`), minimum SQNR is `9.9361 dB` (calibrated floor `>= 8.0 dB`) and mean SQNR is `36.1736 dB` (calibrated floor `>= 24.00 dB`), with zero non-finite values. Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery remain `NOT_RUN_IN_STAGE2` and are deferred to full-model evaluation.

| Codec | Tensor | Shape (Sampling) | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: |
| `E8_H64` | `backbone.layers.3.mixer.gate.weight` | `128x2688` (`full`) | `17.8878` | `0.007685` | `0.046387` |
| `FP32_RAW` | `backbone.layers.4.mixer.A_log` | `64` (`full`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `backbone.layers.3.mixer.experts.100.down_proj.weight` | `2688x1856` (`strided_first_mid_last`) | `9.9361` | `0.005857` | `0.030273` |
| `E8_H64` | `backbone.layers.6.mixer.gate.weight` | `128x2688` (`full`) | `17.8704` | `0.006494` | `0.035645` |

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
