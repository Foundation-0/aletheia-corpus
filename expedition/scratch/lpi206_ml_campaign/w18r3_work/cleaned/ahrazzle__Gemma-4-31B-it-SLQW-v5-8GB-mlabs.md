---
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
base_model:
- google/gemma-4-31B-it
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- vertical
- slqw-v5
- quantized
- 8gb-vram
---

# Gemma-4-31B-it-SLQW-v5-8GB-mlabs

## In plain words

Moissanite Gemma-4 31B v2 is a compressed copy of Google's gemma-4-31B-it, an instruction-tuned text model that reads a prompt and writes a reply. It is built from the upstream weights, repacked into one `.slqw v5` archive of 7.2410 GiB that aims to run inside 8 GiB of GPU memory and 31 GiB of host RAM. It is meant for people who want a 31B-class model on a small GPU. It is not for images, video or audio: 356 upstream vision and projector tensors were dropped, so it is text-only. Running it needs a CUDA runtime that understands the `.slqw` format, plus the whole repository kept next to the binary. The honest trade-off is precision loss from compression: zero-shot dequantization measured a minimum SQNR of 7.1843 dB, and full-model perplexity, accuracy, speed and real 8 GiB GPU behaviour remain unverified.

| Quick read | Result |
| :--- | :--- |
| Base model | `google/gemma-4-31B-it` |
| Archive size | 7.2410 GiB (`7,774,921,920 B`) |
| Target hardware | 8 GiB VRAM, 31 GiB host RAM |
| Context | 16384 tokens (unverified) |
| Quality (dequantization SQNR) | min 7.1843 dB, quantized-only mean 16.4715 dB |
| Speed, energy | Not recorded |
| Licence | apache-2.0 |

### What is new here, in simple terms

- **Tighter MLP compression:** the feed-forward (MLP) projections use `D4_4D4STAR_H64` at 1.5625 bits per weight, the most aggressive codec here, because those layers tolerate coarser rounding. It is like storing bulk grain in bigger sacks.
- **`D4_SHIFT256_H64` for attention:** attention projections keep more precision at 2.125 bits per weight, since attention decides where to look and errors there matter more.
- **Tied embeddings:** the input embedding table and the output LM head are the same tensor, stored once in `MXFP8_G32` (8-bit floating point with one shared scale per 32 values), which saves memory.
- **`k_eq_v` shared global KV:** in the global attention layers the keys and values share one tensor, roughly halving what must be remembered per token.
- **`FP32_RAW`:** 421 small or sensitive tensors, such as norms, are kept exact.
- **Lattice codecs:** the D4 codecs round groups of numbers onto the D4 lattice, a regular grid that packs points densely (like stacked oranges), then store which grid point was chosen plus one scale byte.


`google/gemma-4-31B-it` (pinned upstream commit `842da3794eaa0b77d5f08bae87a17459d91ff475`) is packed here into a single `.slqw v5` binary archive (7.2410 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. Dense 31B text-only packaging using 1.5625 bpw D4_4D4STAR_H64 (25 B per 128 weights) MLP projections, 2.125 bpw D4_SHIFT256_H64 (17 B per 64 weights) attention projections, tied MXFP8_G32 (8.25 bpw) embeddings/LM head, and target k_eq_v shared global KV. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`) |
| Archive file | `*.slqw` (`7,774,921,920 B`, `7.2410 GiB`) |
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
hf download ahrazzle/Gemma-4-31B-it-SLQW-v5-8GB-mlabs --local-dir ./Gemma-4-31B-it-SLQW-v5-8GB-mlabs
cd ./Gemma-4-31B-it-SLQW-v5-8GB-mlabs && sha256sum -c SHA256SUMS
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
