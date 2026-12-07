---
license: apache-2.0
license_link: https://huggingface.co/openai/gpt-oss-20b/blob/6cee5e81ee83917806bbde320786a8fb61efebee/LICENSE
base_model:
- openai/gpt-oss-20b
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliGPT-OSS 20B v2 (`.slqw v5`)

`openai/gpt-oss-20b` (pinned upstream commit `6cee5e81ee83917806bbde320786a8fb61efebee`) is packed here into a single `.slqw v5` binary archive (5.8714 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. 32-expert MoE packaging designed for analytic query-side k_proj.bias handling alongside per-head attention sinks. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `openai/gpt-oss-20b` (`6cee5e81ee83917806bbde320786a8fb61efebee`) |
| Archive file | `siligptoss_20b_v2.slqw` (`6,304,412,608 B`, `5.8714 GiB`) |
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
hf download ahrazzle/siligptoss-20b-v2 --local-dir ./siligptoss-20b-v2
cd ./siligptoss-20b-v2 && sha256sum -c SHA256SUMS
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
