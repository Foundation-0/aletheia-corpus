---
license: apache-2.0
license_link: https://huggingface.co/openai/gpt-oss-20b/blob/6cee5e81ee83917806bbde320786a8fb61efebee/LICENSE
base_model:
- openai/gpt-oss-20b
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- vertical
- slqw-v5
- quantized
- 8gb-vram
---

# gpt-oss-20b-SLQW-v5-8GB-mlabs

## In plain words

GPT-OSS 20B v2 is a compressed copy of OpenAI's gpt-oss-20b, a text generation model that reads a prompt and writes a continuation. It is built from the upstream weights, repacked into one `.slqw v5` archive of 5.8714 GiB that aims to run inside 8 GiB of GPU memory and 31 GiB of host RAM. It is meant for people who want to fit a 20B-class model on a small GPU. It is not for images, audio or any non-text input, since the upstream checkpoint is text-only. Running it needs a CUDA runtime that understands the `.slqw` format, plus the whole repository (config, licence, receipts, checksums) kept next to the binary. The honest trade-off is that weight compression loses some precision: zero-shot dequantization measured a minimum SQNR of 9.9880 dB, and full-model perplexity, accuracy, speed and real 8 GiB GPU behaviour have not been run yet.

| Quick read | Result |
| :--- | :--- |
| Base model | `openai/gpt-oss-20b` |
| Archive size | 5.8714 GiB (`6,304,412,608 B`) |
| Target hardware | 8 GiB VRAM, 31 GiB host RAM |
| Context | 32768 tokens (unverified) |
| Quality (dequantization SQNR) | min 9.9880 dB, quantized-only mean 17.3730 dB |
| Speed, energy | Not recorded |
| Licence | apache-2.0 |

### What is new here, in simple terms

- **Mixed block codecs:** each block of weights is stored as a short code plus one scale byte, and different tensors get different codecs. This is like packing a shelf of odd-sized books by choosing the box shape that wastes the least space.
- **`E8_H64` and `D4_SHIFT256_H64`:** these round groups of numbers onto the E8 and D4 lattices, regular grids that pack points densely (think of stacking oranges), then store which grid point was chosen.
- **`MXFP8_G32`:** 8-bit floating point with one shared scale per 32 values, used for the embedding table where a coarser code is acceptable.
- **`FP32_RAW`:** a few sensitive tensors, such as layer norms, are kept exact instead of compressed.
- **Analytic query-side `k_proj.bias`:** one bias term is computed by formula at query time rather than stored, saving space without changing the result.
- **Per-head attention sinks:** each attention head keeps an extra always-available slot, so it can choose to attend to nothing in the prompt rather than being forced to spread weight over real tokens.


`openai/gpt-oss-20b` (pinned upstream commit `6cee5e81ee83917806bbde320786a8fb61efebee`) is packed here into a single `.slqw v5` binary archive (5.8714 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. 32-expert MoE packaging designed for analytic query-side k_proj.bias handling alongside per-head attention sinks. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `openai/gpt-oss-20b` (`6cee5e81ee83917806bbde320786a8fb61efebee`) |
| Archive file | `*.slqw` (`6,304,412,608 B`, `5.8714 GiB`) |
| Archive SHA-256 | `84fb35ec4fb46713753d17d647dd3bfdaf6839bc99843d910f0661dd58b89497` |
| Header geometry (Layers / Hidden / Vocab) | `24` / `2880` / `201088` |
| Tensors packed / stripped | `1,899` packed / `0` stripped (text-only) |
| Active codec histogram | `D4_SHIFT256_H64`: 1608, `E8_H64`: 97, `FP32_RAW`: 193, `MXFP8_G32`: 1 |
| Embedding / LM head codecs | `MXFP8_G32` / `E8_H64` |
| Linear codecs (Sensitive / MLP / MoE) | `E8_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` (`32` experts, top-`4`) |
| Block storage rates (incl. scale byte) | `D4_4D4STAR_H64`: `1.5625` bpw (`25 B / 128`); `D4_SHIFT256_H64`: `2.125` bpw (`17 B / 64`); `E8_H64` & `E8_PLE_OFFLINE`: `4.125` bpw (`33 B / 64`); `MXFP8_G32`: `8.25` bpw (`33 B / 32`) |
| Target runtime context / KV mode *(unverified in Stage-2)* | `32768` tokens / `nvfp4` |
| Inherited license | `apache-2.0` — full text in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt) |

## Getting Started

Pull the complete repository so `config.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, and `SHA256SUMS` stay alongside the binary archive:

```bash
hf download ahrazzle/gpt-oss-20b-SLQW-v5-8GB-mlabs --local-dir ./gpt-oss-20b-SLQW-v5-8GB-mlabs
cd ./gpt-oss-20b-SLQW-v5-8GB-mlabs && sha256sum -c SHA256SUMS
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

Standalone CPU verification checked `.slqw v5` binary header geometry, payload CRC-32 and SHA-256, `SHA256SUMS` parity, and zero-shot dequantization SQNR against pinned upstream safetensors weights (`stage2_sqnr_receipt.json`, SHA-256 `82402b105b3b76078c7750862b7367b91313ec204bf5c711802f189b598be163`). Across `5` non-scalar checked tensors covering every active archive codec (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `9.9880 dB` (calibrated floor `>= 8.0 dB`), quantized-only mean SQNR is `17.3730 dB` (calibrated floor `>= 12.50 dB`, computed strictly without `FP32_RAW`), `FP32_RAW` exactness min SQNR is `99.0000 dB` (`>= 60.0 dB`), and overall mean SQNR is `33.6984 dB`, with zero non-finite values. Full-model causal LM perplexity (NLL/PPL), `K=1` LoRA recovery, and 8 GiB Ampere GPU execution remain `NOT_RUN_IN_STAGE2` and are deferred to full-model runtime evaluation.

| Codec | Tensor | Full Shape (Sampling) | Sampled / Total Elems | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: | :---: |
| `E8_H64` | `model.layers.7.self_attn.k_proj.weight` | `512x2880` (`full`) | `1,474,560 / 1,474,560` (`100.00%`) | `18.0886` | `0.002800` | `0.386719` |
| `MXFP8_G32` | `model.embed_tokens.weight` | `201088x2880` (`strided_first_mid_last`) | `262,080 / 579,133,440` (`0.05%`) | `31.4243` | `0.057131` | `2.000000` |
| `FP32_RAW` | `model.layers.6.post_attention_layernorm.weight` | `2880` (`full`) | `2,880 / 2,880` (`100.00%`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `model.layers.7.mlp.router.weight` | `32x2880` (`full`) | `92,160 / 92,160` (`100.00%`) | `9.9913` | `0.002640` | `0.019043` |
| `D4_SHIFT256_H64` | `model.layers.6.mlp.experts.down_proj.expert_0` | `2880x2880` (`strided_first_mid_last`) | `262,080 / 8,294,400` (`3.16%`) | `9.9880` | `0.075770` | `0.875000` |

## Scope & Limitations

- **Text-only modality scope:** 0 tensors stripped (upstream base checkpoint is text-only).
- **Unverified runtime & downstream metrics:** Weight quantization trades parameter precision for memory footprint; full-model causal LM perplexity, task accuracy, `K=1` LoRA recovery, and 8 GiB Ampere VRAM fit/throughput are `NOT_RUN_IN_STAGE2` and depend on both the runtime kernel implementation and prompt distribution.
- **Upstream licensing:** All redistributed weights remain governed by the upstream license bundled in `LICENSE` and summarized in `NOTICE_UPSTREAM_LICENSE.txt` (https://huggingface.co/openai/gpt-oss-20b/blob/6cee5e81ee83917806bbde320786a8fb61efebee/LICENSE).
