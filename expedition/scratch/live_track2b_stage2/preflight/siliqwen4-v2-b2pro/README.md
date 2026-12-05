---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/849378c8db0d4537b7c6731738147378729d8920/LICENSE
base_model:
- Qwen/Qwen4-35B-A3B
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliQwen-4 v2 (`.slqw v5`)

This repository packages `Qwen/Qwen4-35B-A3B` (pinned commit `849378c8db0d4537b7c6731738147378729d8920`) into a single `.slqw v5` container built for 8 GiB Ampere GPUs and 31 GiB host memory. Bijective L2_plus_tiered PLE page permutation with R^2_adj >= 0.30 centroid gate, NVFP4 KV cache, and Block-4 QSA sparse indexer.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `Qwen/Qwen4-35B-A3B` (`849378c8db0d4537b7c6731738147378729d8920`) |
| Archive file | `siliqwen4_v2_b2pro.slqw` (`15,687,935,296 B`) |
| Archive SHA-256 | `077a4097771946291ca4b302064dc0557d40c4cf3626b0faf898c1468614dd8b` |
| Layers / Hidden / Vocab | `40` / `2048` / `248320` |
| Quantization codecs (Sens / MLP / MoE / LM head) | `E8_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` / `E8_H64` |
| Target context / KV mode | `32768` tokens / `nvfp4` |
| Inherited license | `apache-2.0` |

## Getting Started

Pull the complete repository so `config.json`, checksums, and upstream license notice stay alongside the binary archive:

```bash
hf download ahrazzle/siliqwen4-v2-b2pro --local-dir ./siliqwen4-v2-b2pro
sha256sum -c ./siliqwen4-v2-b2pro/SHA256SUMS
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

Stage-1 packing and Stage-2 standalone verification checked `.slqw v5` header routing metadata, payload CRC-32, `SHA256SUMS` file parity, and zero-shot dequantization SQNR against pinned upstream weights (4 tensors verified; min SQNR `9.95 dB`, mean SQNR `39.60 dB`, calibrated floor `>= 8.0 dB`). Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery are `NOT_RUN_IN_STAGE2` and deferred to dedicated full-model evaluation.

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
