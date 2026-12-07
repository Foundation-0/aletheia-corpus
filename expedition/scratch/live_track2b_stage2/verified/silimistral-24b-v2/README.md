---
license: apache-2.0
license_link: https://huggingface.co/mistralai/Devstral-Small-2-24B-Instruct-2512/blob/d9ff3a2e073c5593f4d4fef4513eb067e862839f/LICENSE
base_model:
- mistralai/Devstral-Small-2-24B-Instruct-2512
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliMistral Devstral-24B v2 (`.slqw v5`)

This repository packages `mistralai/Devstral-Small-2-24B-Instruct-2512` (pinned commit `d9ff3a2e073c5593f4d4fef4513eb067e862839f`) into a single `.slqw v5` container built for 8 GiB Ampere GPUs and 31 GiB host memory. Dense 40-layer GQA and SwiGLU reusing core kernels without additional adapters.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `mistralai/Devstral-Small-2-24B-Instruct-2512` (`d9ff3a2e073c5593f4d4fef4513eb067e862839f`) |
| Archive file | `silimistral_24b_v2.slqw` (`7,468,934,848 B`) |
| Archive SHA-256 | `375b70de84575539143c5a628be92010ff007b725e19d5ee76bfe9898bf7688f` |
| Layers / Hidden / Vocab | `40` / `5120` / `131072` |
| Quantization codecs (Sens / MLP / MoE / LM head) | `E8_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` / `E8_H64` |
| Target context / KV mode | `16384` tokens / `nvfp4` |
| Inherited license | `apache-2.0` |

## Getting Started

Pull the complete repository so `config.json`, checksums, and upstream license notice stay alongside the binary archive:

```bash
hf download ahrazzle/silimistral-24b-v2 --local-dir ./silimistral-24b-v2
sha256sum -c ./silimistral-24b-v2/SHA256SUMS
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

Stage-1 packing and Stage-2 standalone verification checked `.slqw v5` header routing metadata, payload CRC-32, `SHA256SUMS` file parity, and zero-shot dequantization SQNR against pinned upstream weights (`stage2_sqnr_receipt.json`, SHA-256 `d5add38a4cc6cc5a8756d9462bd7c1cd87fc454b856b43f812338c2cc76cf564`). Across 4 checked tensors covering all active archive codecs (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `9.5871 dB` (calibrated floor `>= 8.0 dB`) and mean SQNR is `39.5382 dB` (calibrated floor `>= 25.50 dB`), with zero non-finite values. Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery remain `NOT_RUN_IN_STAGE2` and are deferred to full-model evaluation.

| Codec | Tensor | Shape (Sampling) | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: |
| `E8_H64` | `language_model.model.layers.0.self_attn.k_proj.weight` | `1024x5120` (`strided_first_mid_last`) | `18.0088` | `0.000979` | `0.007568` |
| `MXFP8_G32` | `language_model.model.embed_tokens.weight` | `131072x5120` (`strided_first_mid_last`) | `31.5568` | `0.000064` | `0.002441` |
| `FP32_RAW` | `language_model.model.layers.0.mlp.down_proj.activation_scale` | `1` (`full`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `language_model.model.layers.0.mlp.down_proj.weight` | `5120x32768` (`strided_first_mid_last`) | `9.5871` | `0.000903` | `0.004330` |

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
