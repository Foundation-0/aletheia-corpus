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

Stage-1 packing verified `.slqw v5` header routing metadata, payload CRC-32, and `SHA256SUMS` file parity during archive assembly. `Stage-2 standalone verify: NOT_RUN` (no standalone Stage-2 upstream SQNR verification job is scheduled for this archive). Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery are `NOT_RUN_IN_STAGE1` and deferred to dedicated full-model evaluation.

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
