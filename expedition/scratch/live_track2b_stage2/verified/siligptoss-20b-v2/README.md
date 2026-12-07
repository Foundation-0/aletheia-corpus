---
license: apache-2.0
license_link: https://huggingface.co/openai/gpt-oss-20b/blob/6cee5e81ee83917806bbde320786a8fb61efebee/LICENSE
base_model:
- openai/gpt-oss-20b
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliGPT-OSS 20B v2 (`.slqw v5`)

This repository packages `openai/gpt-oss-20b` (pinned commit `6cee5e81ee83917806bbde320786a8fb61efebee`) into a single `.slqw v5` container built for 8 GiB Ampere GPUs and 31 GiB host memory. Separates k_proj.bias analytically on the query side at 0 bpw alongside per-head attention sinks.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `openai/gpt-oss-20b` (`6cee5e81ee83917806bbde320786a8fb61efebee`) |
| Archive file | `siligptoss_20b_v2.slqw` (`6,304,412,608 B`) |
| Archive SHA-256 | `84fb35ec4fb46713753d17d647dd3bfdaf6839bc99843d910f0661dd58b89497` |
| Layers / Hidden / Vocab | `24` / `2880` / `201088` |
| Quantization codecs (Sens / MLP / MoE / LM head) | `E8_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` / `E8_H64` |
| Target context / KV mode | `32768` tokens / `nvfp4` |
| Inherited license | `apache-2.0` |

## Getting Started

Pull the complete repository so `config.json`, checksums, and upstream license notice stay alongside the binary archive:

```bash
hf download ahrazzle/siligptoss-20b-v2 --local-dir ./siligptoss-20b-v2
sha256sum -c ./siligptoss-20b-v2/SHA256SUMS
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

Stage-1 packing and Stage-2 standalone verification checked `.slqw v5` header routing metadata, payload CRC-32, `SHA256SUMS` file parity, and zero-shot dequantization SQNR against pinned upstream weights (`stage2_sqnr_receipt.json`, SHA-256 `bf88524fe9614b0172b44e4f471412cbbaba8a80d8e14955952f4aa1f28b9d8f`). Across 4 checked tensors covering all active archive codecs (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `10.5590 dB` (calibrated floor `>= 8.0 dB`) and mean SQNR is `39.7680 dB` (calibrated floor `>= 25.50 dB`), with zero non-finite values. Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery remain `NOT_RUN_IN_STAGE2` and are deferred to full-model evaluation.

| Codec | Tensor | Shape (Sampling) | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: |
| `E8_H64` | `model.layers.7.self_attn.k_proj.weight` | `512x2880` (`full`) | `18.0886` | `0.002800` | `0.386719` |
| `MXFP8_G32` | `model.embed_tokens.weight` | `201088x2880` (`strided_first_mid_last`) | `31.4243` | `0.057131` | `2.000000` |
| `FP32_RAW` | `model.layers.7.mlp.router.bias` | `32` (`full`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `model.layers.6.mlp.experts.down_proj_bias` | `32x2880` (`full`) | `10.5590` | `0.173168` | `2.750000` |

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
