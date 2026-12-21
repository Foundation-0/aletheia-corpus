---
license: apache-2.0
license_link: https://www.apache.org/licenses/LICENSE-2.0.txt
base_model:
- mistralai/Devstral-Small-2-24B-Instruct-2512
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- vertical
- slqw-v5
- quantized
- 8gb-vram
---

# Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs

## In plain words

Devstral-24B v2 is a compressed copy of Mistral's Devstral-Small-2-24B-Instruct-2512, an instruction-following text model that reads a prompt and writes a reply. It is built from the upstream weights, repacked into one `.slqw v5` archive of 6.9560 GiB that aims to run inside 8 GiB of GPU memory and 31 GiB of host RAM. It is meant for people who want a 24B-class model on a small GPU. It is not for images, video or audio: the 222 upstream vision and projector tensors were dropped, so it is text-only. Running it needs a CUDA runtime that understands the `.slqw` format, plus the whole repository kept next to the binary. The honest trade-off is that compression costs precision: zero-shot dequantization measured a minimum SQNR of 9.5871 dB, and full-model perplexity, accuracy, speed and real 8 GiB GPU behaviour remain unverified.

| Quick read | Result |
| :--- | :--- |
| Base model | `mistralai/Devstral-Small-2-24B-Instruct-2512` |
| Archive size | 6.9560 GiB (`7,468,934,848 B`) |
| Target hardware | 8 GiB VRAM, 31 GiB host RAM |
| Context | 16384 tokens (unverified) |
| Quality (dequantization SQNR) | min 9.5871 dB, quantized-only mean 19.7176 dB |
| Speed, energy | Not recorded |
| Licence | apache-2.0 |

### What is new here, in simple terms

- **Different codec per job:** attention weights use `E8_H64` at 4.125 bits per weight while the MLP layers use `D4_SHIFT256_H64` at 2.125 bits per weight, so the parts that matter most keep more precision. Think of giving the fine print a bigger box than the bulk goods.
- **`E8_H64` and `D4_SHIFT256_H64`:** these round groups of numbers onto the E8 and D4 lattices, regular grids that pack points densely (like stacked oranges), then store which grid point was picked plus one scale byte.
- **`MXFP8_G32`:** 8-bit floating point with one shared scale per 32 values, used for the embedding table.
- **`FP32_RAW`:** 361 tensors, mostly small ones such as layer norms, are kept exact instead of compressed.
- **Vision stripping:** the image and projector parts of the upstream model are removed, which is what makes the archive text-only and smaller.


`mistralai/Devstral-Small-2-24B-Instruct-2512` (pinned upstream commit `d9ff3a2e073c5593f4d4fef4513eb067e862839f`) is packed here into a single `.slqw v5` binary archive (6.9560 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. Dense 40-layer GQA and SwiGLU text-only packaging using 4.125 bpw E8_H64 (33 B per 64 weights) attention and 2.125 bpw D4_SHIFT256_H64 (17 B per 64 weights) MLP projections. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `mistralai/Devstral-Small-2-24B-Instruct-2512` (`d9ff3a2e073c5593f4d4fef4513eb067e862839f`) |
| Archive file | `*.slqw` (`7,468,934,848 B`, `6.9560 GiB`) |
| Archive SHA-256 | `375b70de84575539143c5a628be92010ff007b725e19d5ee76bfe9898bf7688f` |
| Header geometry (Layers / Hidden / Vocab) | `40` / `5120` / `131072` |
| Tensors packed / stripped | `643` packed / `222` stripped (vision, multimodal_projector) |
| Active codec histogram | `D4_SHIFT256_H64`: 120, `E8_H64`: 161, `FP32_RAW`: 361, `MXFP8_G32`: 1 |
| Embedding / LM head codecs | `MXFP8_G32` / `E8_H64` |
| Linear codecs (Sensitive / MLP / MoE) | `E8_H64` / `D4_SHIFT256_H64` / N/A (dense) |
| Block storage rates (incl. scale byte) | `D4_4D4STAR_H64`: `1.5625` bpw (`25 B / 128`); `D4_SHIFT256_H64`: `2.125` bpw (`17 B / 64`); `E8_H64` & `E8_PLE_OFFLINE`: `4.125` bpw (`33 B / 64`); `MXFP8_G32`: `8.25` bpw (`33 B / 32`) |
| Target runtime context / KV mode *(unverified in Stage-2)* | `16384` tokens / `nvfp4` |
| Inherited license | `apache-2.0` — full text in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt) |

## Getting Started

Pull the complete repository so `config.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, and `SHA256SUMS` stay alongside the binary archive:

```bash
hf download ahrazzle/Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs --local-dir ./Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs
cd ./Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs && sha256sum -c SHA256SUMS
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

Standalone CPU verification checked `.slqw v5` binary header geometry, payload CRC-32 and SHA-256, `SHA256SUMS` parity, and zero-shot dequantization SQNR against pinned upstream safetensors weights (`stage2_sqnr_receipt.json`, SHA-256 `bf96aa4288b8935d374d87307a56d6a9feb95c02f225b657575f952849d4a208`). Across `4` non-scalar checked tensors covering every active archive codec (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `9.5871 dB` (calibrated floor `>= 8.0 dB`), quantized-only mean SQNR is `19.7176 dB` (calibrated floor `>= 14.00 dB`, computed strictly without `FP32_RAW`), `FP32_RAW` exactness min SQNR is `99.0000 dB` (`>= 60.0 dB`), and overall mean SQNR is `39.5382 dB`, with zero non-finite values. Full-model causal LM perplexity (NLL/PPL), `K=1` LoRA recovery, and 8 GiB Ampere GPU execution remain `NOT_RUN_IN_STAGE2` and are deferred to full-model runtime evaluation.

| Codec | Tensor | Full Shape (Sampling) | Sampled / Total Elems | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: | :---: |
| `E8_H64` | `language_model.model.layers.0.self_attn.k_proj.weight` | `1024x5120` (`strided_first_mid_last`) | `261,120 / 5,242,880` (`4.98%`) | `18.0088` | `0.000979` | `0.007568` |
| `MXFP8_G32` | `language_model.model.embed_tokens.weight` | `131072x5120` (`strided_first_mid_last`) | `261,120 / 671,088,640` (`0.04%`) | `31.5568` | `0.000064` | `0.002441` |
| `FP32_RAW` | `language_model.model.layers.0.input_layernorm.weight` | `5120` (`full`) | `5,120 / 5,120` (`100.00%`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `language_model.model.layers.0.mlp.down_proj.weight` | `5120x32768` (`strided_first_mid_last`) | `262,144 / 167,772,160` (`0.16%`) | `9.5871` | `0.000903` | `0.004330` |

## Scope & Limitations

- **Text-only modality scope:** 222 upstream vision, multimodal_projector tensors were omitted during `.slqw v5` packing; this checkpoint is text-only and does not accept image, video, or audio inputs or run omitted auxiliary heads.
- **Unverified runtime & downstream metrics:** Weight quantization trades parameter precision for memory footprint; full-model causal LM perplexity, task accuracy, `K=1` LoRA recovery, and 8 GiB Ampere VRAM fit/throughput are `NOT_RUN_IN_STAGE2` and depend on both the runtime kernel implementation and prompt distribution.
- **Upstream licensing:** All redistributed weights remain governed by the upstream license bundled in `LICENSE` and summarized in `NOTICE_UPSTREAM_LICENSE.txt` (https://www.apache.org/licenses/LICENSE-2.0.txt).
