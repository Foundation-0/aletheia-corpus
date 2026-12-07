---
license: apache-2.0
license_link: https://huggingface.co/google/gemma-4-31B-it/blob/842da3794eaa0b77d5f08bae87a17459d91ff475/LICENSE
base_model:
- google/gemma-4-31B-it
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliGemma-4 31B v2 (`.slqw v5`)

This repository packages `google/gemma-4-31B-it` (pinned commit `842da3794eaa0b77d5f08bae87a17459d91ff475`) into a single `.slqw v5` container built for 8 GiB Ampere GPUs and 31 GiB host memory. Dense 31B using 1.5625 bpw D4/4D4* MLP, 2.125 bpw attention, and k_eq_v shared global KV.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`) |
| Archive file | `siligemma4_31b_v2.slqw` (`7,774,921,920 B`) |
| Archive SHA-256 | `5eec973a7000f96d4eec74c536089ef2a26d8f73de8083fa1cb936254ef6d433` |
| Layers / Hidden / Vocab | `60` / `5376` / `262144` |
| Quantization codecs (Sens / MLP / MoE / LM head) | `D4_SHIFT256_H64` / `D4_4D4STAR_H64` / `D4_SHIFT256_H64` / `E8_H64` |
| Target context / KV mode | `16384` tokens / `nvfp4` |
| Inherited license | `apache-2.0` |

## Getting Started

Pull the complete repository so `config.json`, checksums, and upstream license notice stay alongside the binary archive:

```bash
hf download ahrazzle/siligemma4-31b-v2 --local-dir ./siligemma4-31b-v2
sha256sum -c ./siligemma4-31b-v2/SHA256SUMS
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

Stage-1 packing and Stage-2 standalone verification checked `.slqw v5` header routing metadata, payload CRC-32, `SHA256SUMS` file parity, and zero-shot dequantization SQNR against pinned upstream weights (`stage2_sqnr_receipt.json`, SHA-256 `a29007a4fe7147c21f12ed57809bee86d5d7105931c4a9b1b828a300f96e8c8f`). Across 4 checked tensors covering all active archive codecs (`D4_4D4STAR_H64`, `D4_SHIFT256_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `7.1843 dB` (calibrated floor `>= 6.0 dB`) and mean SQNR is `37.1036 dB` (calibrated floor `>= 23.50 dB`), with zero non-finite values. Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery remain `NOT_RUN_IN_STAGE2` and are deferred to full-model evaluation.

| Codec | Tensor | Shape (Sampling) | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: |
| `D4_4D4STAR_H64` | `model.language_model.layers.0.mlp.down_proj.weight` | `5376x21504` (`strided_first_mid_last`) | `7.1843` | `0.004900` | `0.026367` |
| `MXFP8_G32` | `model.language_model.embed_tokens.weight` | `262144x5376` (`strided_first_mid_last`) | `32.2749` | `0.000346` | `0.013672` |
| `FP32_RAW` | `model.language_model.layers.0.layer_scalar` | `1` (`full`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `model.language_model.layers.0.self_attn.k_proj.weight` | `4096x5376` (`strided_first_mid_last`) | `9.9553` | `0.005430` | `0.038574` |

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
