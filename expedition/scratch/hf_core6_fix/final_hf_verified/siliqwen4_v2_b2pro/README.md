---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/849378c8db0d4537b7c6731738147378729d8920/LICENSE
base_model:
- Qwen/Qwen4-35B-A3B
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- sili-vertical
- slqw-v5
- quantized
- 8gb-vram
---

# SiliQwen-4 v2 (`.slqw v5`)

`Qwen/Qwen4-35B-A3B` (pinned upstream commit `849378c8db0d4537b7c6731738147378729d8920`) is packed here into a single `.slqw v5` binary archive (14.6105 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. Planned runtime design pairs tiered PLE page permutation (targeting an R^2_adj >= 0.30 centroid gate), NVFP4 KV cache, and Block-4 QSA sparse indexing; those runtime kernels remain unverified pending Stage-3 GPU evaluation. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `Qwen/Qwen4-35B-A3B` (`849378c8db0d4537b7c6731738147378729d8920`) |
| Archive file | `siliqwen4_v2_b2pro.slqw` (`15,687,935,296 B`, `14.6105 GiB`) |
| Archive SHA-256 | `077a4097771946291ca4b302064dc0557d40c4cf3626b0faf898c1468614dd8b` |
| Header geometry (Layers / Hidden / Vocab) | `40` / `2048` / `248320` |
| Tensors packed / stripped | `21,502` packed / `364` stripped (vision, mtp) |
| Active codec histogram | `D4_SHIFT256_H64`: 20808, `E8_H64`: 445, `FP32_RAW`: 245, `INT64_RAW`: 3, `MXFP8_G32`: 1 |
| Embedding / LM head codecs | `MXFP8_G32` / `E8_H64` |
| Linear codecs (Sensitive / MLP / MoE) | `E8_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` (`256` experts, top-`8`) |
| Block storage rates (incl. scale byte) | `D4_4D4STAR_H64`: `1.5625` bpw (`25 B / 128`); `D4_SHIFT256_H64`: `2.125` bpw (`17 B / 64`); `E8_H64` & `E8_PLE_OFFLINE`: `4.125` bpw (`33 B / 64`); `MXFP8_G32`: `8.25` bpw (`33 B / 32`) |
| Target runtime context / KV mode *(unverified in Stage-2)* | `32768` tokens / `nvfp4` |
| Inherited license | `apache-2.0` — full text in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt) |

## Getting Started

Pull the complete repository so `config.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, and `SHA256SUMS` stay alongside the binary archive:

```bash
hf download ahrazzle/siliqwen4-v2-b2pro --local-dir ./siliqwen4-v2-b2pro
cd ./siliqwen4-v2-b2pro && sha256sum -c SHA256SUMS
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

Standalone CPU verification checked `.slqw v5` binary header geometry, payload CRC-32 and SHA-256, `SHA256SUMS` parity, and zero-shot dequantization SQNR against pinned upstream safetensors weights (`stage2_sqnr_receipt.json`, SHA-256 `88318d90273c5f529d92a0a5046e6157f65ead7156b9860ab9796898a443d9b0`). Across `5` non-scalar checked tensors covering every active archive codec (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`), minimum SQNR is `9.9335 dB` (calibrated floor `>= 8.0 dB`), quantized-only mean SQNR is `17.3383 dB` (calibrated floor `>= 12.50 dB`, computed strictly without `FP32_RAW`), `FP32_RAW` exactness min SQNR is `99.0000 dB` (`>= 60.0 dB`), and overall mean SQNR is `33.6707 dB`, with zero non-finite values. Full-model causal LM perplexity (NLL/PPL), `K=1` LoRA recovery, and 8 GiB Ampere GPU execution remain `NOT_RUN_IN_STAGE2` and are deferred to full-model runtime evaluation.

| Codec | Tensor | Full Shape (Sampling) | Sampled / Total Elems | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: | :---: |
| `E8_H64` | `model.language_model.layers.12.mlp_hyper_connection.block_inject_weight.weight` | `4x8192` (`full`) | `32,768 / 32,768` (`100.00%`) | `17.9789` | `0.005906` | `0.047852` |
| `MXFP8_G32` | `model.language_model.embed_tokens.weight` | `248320x2048` (`strided_first_mid_last`) | `262,144 / 508,559,360` (`0.05%`) | `31.4821` | `0.000255` | `0.003906` |
| `FP32_RAW` | `model.language_model.layers.1.ple.norm_query.weight` | `8192` (`full`) | `8,192 / 8,192` (`100.00%`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `model.language_model.layers.11.mlp.gate.weight` | `256x2048` (`full`) | `524,288 / 524,288` (`100.00%`) | `9.9335` | `0.009139` | `0.068359` |
| `D4_SHIFT256_H64` | `model.language_model.layers.0.mlp.experts.down_proj.expert_0` | `2048x512` (`full`) | `1,048,576 / 1,048,576` (`100.00%`) | `9.9589` | `0.008255` | `0.109375` |

## Scope & Limitations

- **Text-only modality scope:** 364 upstream vision, mtp tensors were omitted during `.slqw v5` packing; this checkpoint is text-only and does not accept image, video, or audio inputs or run omitted auxiliary heads.
- **Unverified runtime & downstream metrics:** Weight quantization trades parameter precision for memory footprint; full-model causal LM perplexity, task accuracy, `K=1` LoRA recovery, and 8 GiB Ampere VRAM fit/throughput are `NOT_RUN_IN_STAGE2` and depend on both the runtime kernel implementation and prompt distribution.
- **Upstream licensing:** All redistributed weights remain governed by the upstream license bundled in `LICENSE` and summarized in `NOTICE_UPSTREAM_LICENSE.txt` (https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/849378c8db0d4537b7c6731738147378729d8920/LICENSE).
