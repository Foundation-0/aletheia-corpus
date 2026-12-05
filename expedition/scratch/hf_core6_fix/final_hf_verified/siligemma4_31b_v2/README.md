---
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
base_model:
- google/gemma-4-31B-it
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliGemma-4 31B v2 (`.slqw v5`)

`google/gemma-4-31B-it` (pinned upstream commit `842da3794eaa0b77d5f08bae87a17459d91ff475`) is packed here into a single `.slqw v5` binary archive (7.2410 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. Dense 31B text-only packaging using 1.5625 bpw D4_4D4STAR_H64 (25 B per 128 weights) MLP projections, 2.125 bpw D4_SHIFT256_H64 (17 B per 64 weights) attention projections, tied MXFP8_G32 (8.25 bpw) embeddings/LM head, and target k_eq_v shared global KV. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`) |
| Archive file | `siligemma4_31b_v2.slqw` (`7,774,921,920 B`, `7.2410 GiB`) |
| Archive SHA-256 | `5eec973a7000f96d4eec74c536089ef2a26d8f73de8083fa1cb936254ef6d433` |
| Header geometry (Layers / Hidden / Vocab) | `60` / `5376` / `262144` |
| Tensors packed / stripped | `832` packed / `356` stripped (vision, multimodal_projector) |
| Active codec histogram | `D4_4D4STAR_H64`: 180, `D4_SHIFT256_H64`: 230, `FP32_RAW`: 421, `MXFP8_G32`: 1 |
| Embedding / LM head codecs | `MXFP8_G32` / tied to `embed_tokens` (`MXFP8_G32`) |
| Linear codecs (Sensitive / MLP / MoE) | `D4_SHIFT256_H64` / `D4_4D4STAR_H64` / N/A (dense) |
| Block storage rates (incl. scale byte) | `D4_4D4STAR_H64`: `1.5625` bpw (`25 B / 128`); `D4_SHIFT256_H64`: `2.125` bpw (`17 B / 64`); `E8_H64` & `E8_PLE_OFFLINE`: `4.125` bpw (`33 B / 64`); `MXFP8_G32`: `8.25` bpw (`33 B / 32`) |
| Target runtime context / KV mode *(unverified in Stage-2)* | `16384` tokens / `nvfp4` |
| Inherited license | `apache-2.0` — full text in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt) |

## Getting Started

Pull the complete repository so `config.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, and `SHA256SUMS` stay alongside the binary archive:

```bash
hf download ahrazzle/siligemma4-31b-v2 --local-dir ./siligemma4-31b-v2
cd ./siligemma4-31b-v2 && sha256sum -c SHA256SUMS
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

Standalone CPU verification checked `.slqw v5` binary header geometry, payload CRC-32 and SHA-256, `SHA256SUMS` parity, and zero-shot dequantization SQNR against pinned upstream safetensors weights (`stage2_sqnr_receipt.json`, SHA-256 `ec7dd09ca0d15136675806973442075d75ce89913ea711fb7763b7e5f61cc782`). Across `4` non-scalar checked tensors covering every active archive codec (`D4_4D4STAR_H64`, `D4_SHIFT256_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `7.1843 dB` (calibrated floor `>= 6.0 dB`), quantized-only mean SQNR is `16.4715 dB` (calibrated floor `>= 11.33 dB`, computed strictly without `FP32_RAW`), `FP32_RAW` exactness min SQNR is `99.0000 dB` (`>= 60.0 dB`), and overall mean SQNR is `37.1036 dB`, with zero non-finite values. Full-model causal LM perplexity (NLL/PPL), `K=1` LoRA recovery, and 8 GiB Ampere GPU execution remain `NOT_RUN_IN_STAGE2` and are deferred to full-model runtime evaluation.

| Codec | Tensor | Full Shape (Sampling) | Sampled / Total Elems | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: | :---: |
| `D4_4D4STAR_H64` | `model.language_model.layers.0.mlp.down_proj.weight` | `5376x21504` (`strided_first_mid_last`) | `258,048 / 115,605,504` (`0.22%`) | `7.1843` | `0.004900` | `0.026367` |
| `MXFP8_G32` | `model.language_model.embed_tokens.weight` | `262144x5376` (`strided_first_mid_last`) | `258,048 / 1,409,286,144` (`0.02%`) | `32.2749` | `0.000346` | `0.013672` |
| `FP32_RAW` | `model.language_model.layers.0.self_attn.k_norm.weight` | `256` (`full`) | `256 / 256` (`100.00%`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `model.language_model.layers.0.self_attn.k_proj.weight` | `4096x5376` (`strided_first_mid_last`) | `258,048 / 22,020,096` (`1.17%`) | `9.9553` | `0.005430` | `0.038574` |

## Scope & Limitations

- **Text-only modality scope:** 356 upstream vision, multimodal_projector tensors were omitted during `.slqw v5` packing; this checkpoint is text-only and does not accept image, video, or audio inputs or run omitted auxiliary heads.
- **Unverified runtime & downstream metrics:** Weight quantization trades parameter precision for memory footprint; full-model causal LM perplexity, task accuracy, `K=1` LoRA recovery, and 8 GiB Ampere VRAM fit/throughput are `NOT_RUN_IN_STAGE2` and depend on both the runtime kernel implementation and prompt distribution.
- **Upstream licensing:** All redistributed weights remain governed by the upstream license bundled in `LICENSE` and summarized in `NOTICE_UPSTREAM_LICENSE.txt` (https://ai.google.dev/gemma/docs/gemma_4_license).
