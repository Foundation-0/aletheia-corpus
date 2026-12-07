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

Stage-1 packing verified `.slqw v5` header routing metadata, payload CRC-32, and `SHA256SUMS` file parity during archive assembly. `Stage-2 standalone verify: NOT_RUN` (no standalone Stage-2 upstream SQNR verification job is scheduled for this archive). Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery are `NOT_RUN_IN_STAGE1` and deferred to dedicated full-model evaluation.

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
