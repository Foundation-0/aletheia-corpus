---
license: apache-2.0
license_link: https://huggingface.co/meta-models/Muse-Glimmer-30B/blob/1297fd7dfeac4598948a5d15886968435c81c2b7/LICENSE
base_model:
- meta-models/Muse-Glimmer-30B
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliMuse-Glimmer-30B v2 (`.slqw v5`)

This repository packages `meta-models/Muse-Glimmer-30B` (pinned commit `1297fd7dfeac4598948a5d15886968435c81c2b7`) into a single `.slqw v5` container built for 8 GiB Ampere GPUs and 31 GiB host memory. Dense 52-layer 3:1 SWA-2048 and global NoPE with softcap.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `meta-models/Muse-Glimmer-30B` (`1297fd7dfeac4598948a5d15886968435c81c2b7`) |
| Archive file | `silimuse_30b_v2.slqw` (`8,770,051,200 B`) |
| Archive SHA-256 | `be0e2308bce5406a3a451621dbb0b843387515702237ce28081a2ffa147a3555` |
| Layers / Hidden / Vocab | `52` / `6656` / `202048` |
| Quantization codecs (Sens / MLP / MoE / LM head) | `D4_SHIFT256_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` / `E8_H64` |
| Target context / KV mode | `32768` tokens / `nvfp4` |
| Inherited license | `apache-2.0` |

## Getting Started

Pull the complete repository so `config.json`, checksums, and upstream license notice stay alongside the binary archive:

```bash
hf download ahrazzle/silimuse-30b-v2 --local-dir ./silimuse-30b-v2
sha256sum -c ./silimuse-30b-v2/SHA256SUMS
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

Stage-1 packing and Stage-2 standalone verification checked `.slqw v5` header routing metadata, payload CRC-32, `SHA256SUMS` file parity, and zero-shot dequantization SQNR against pinned upstream weights (`stage2_sqnr_receipt.json`, SHA-256 `ba5225cdfe80ba107437eb45300d6f02e6b95fa01ce801fd1dc3d122a9a43cda`). Across 4 checked tensors covering all active archive codecs (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `9.8396 dB` (calibrated floor `>= 8.0 dB`) and mean SQNR is `39.6008 dB` (calibrated floor `>= 25.50 dB`), with zero non-finite values. Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery remain `NOT_RUN_IN_STAGE2` and are deferred to full-model evaluation.

| Codec | Tensor | Shape (Sampling) | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: |
| `E8_H64` | `lm_head.weight` | `202048x6656` (`strided_first_mid_last`) | `18.0155` | `0.007846` | `0.050049` |
| `MXFP8_G32` | `model.language_model.embed_tokens.weight` | `202048x6656` (`strided_first_mid_last`) | `31.5482` | `0.001653` | `0.011719` |
| `FP32_RAW` | `model.language_model.layers.0.input_layernorm.weight` | `6656` (`full`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `model.language_model.layers.0.self_attn.k_proj.weight` | `256x6656` (`full`) | `9.8396` | `0.001974` | `0.012939` |

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
