---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/849378c8db0d4537b7c6731738147378729d8920/LICENSE
base_model:
- Qwen/Qwen4-35B-A3B
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- vertical
- slqw-v5
- quantized
- 8gb-vram
---

# Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs

## In plain words

Moissanite Qwen-4 v2 is a compressed copy of Qwen's Qwen4-35B-A3B, a text generation model that reads a prompt and writes a continuation. It is built from the upstream weights, repacked into one `.slqw v5` archive of 14.6105 GiB that aims to run inside 8 GiB of GPU memory and 31 GiB of host RAM. It is meant for people who want a large mixture-of-experts model (256 experts, of which 8 fire per token) on a small GPU. It is not for images, video or audio: the 364 upstream vision and mtp tensors were dropped. Running it needs a CUDA runtime that understands the `.slqw` format; its planned sparse indexing, paged embedding and 4-bit KV cache kernels are not yet verified on hardware. The honest trade-off is precision loss from compression: zero-shot dequantization measured a minimum SQNR of 9.9335 dB, and full-model perplexity, accuracy, speed and real 8 GiB GPU behaviour remain unverified.

| Quick read | Result |
| :--- | :--- |
| Base model | `Qwen/Qwen4-35B-A3B` |
| Archive size | 14.6105 GiB (`15,687,935,296 B`) |
| Target hardware | 8 GiB VRAM, 31 GiB host RAM |
| Context | 32768 tokens (unverified) |
| Quality (dequantization SQNR) | min 9.9335 dB, quantized-only mean 17.3383 dB |
| Speed, energy | Not recorded |
| Licence | apache-2.0 |

### What is new here, in simple terms

- **Sparse expert weights:** only a few of the 256 experts run for each token, so most of the compressed weights sit idle. The archive keeps every expert, but each token touches a small slice.
- **`D4_SHIFT256_H64` and `E8_H64` codecs:** these round groups of numbers onto the D4 and E8 lattices, regular grids that pack points densely (like stacked oranges), then store which grid point was chosen plus one scale byte.
- **`MXFP8_G32`:** 8-bit floating point with one shared scale per 32 values, used for the embedding table.
- **`FP32_RAW` and `INT64_RAW`:** a handful of tensors are kept exact, including three stored as 64-bit integers, because they are small or sensitive.
- **Tiered PLE page permutation (planned):** paged embedding tables are reordered so frequently used pages sit together, with a statistical gate on the fit before accepting the order. It is like sorting a filing cabinet by how often each folder is pulled.
- **Block-4 QSA sparse indexing (planned):** attention looks at a sparse set of blocks in the context instead of every token, which cuts work on long prompts.
- **NVFP4 KV cache (planned):** the keys and values remembered for past tokens are stored in 4 bits, shrinking memory as the context grows.


`Qwen/Qwen4-35B-A3B` (pinned upstream commit `849378c8db0d4537b7c6731738147378729d8920`) is packed here into a single `.slqw v5` binary archive (14.6105 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. Planned runtime design pairs tiered PLE page permutation (targeting an R^2_adj >= 0.30 centroid gate), NVFP4 KV cache, and Block-4 QSA sparse indexing; those runtime kernels remain unverified pending Stage-3 GPU evaluation. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `Qwen/Qwen4-35B-A3B` (`849378c8db0d4537b7c6731738147378729d8920`) |
| Archive file | `*.slqw` (`15,687,935,296 B`, `14.6105 GiB`) |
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
hf download ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs --local-dir ./Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs
cd ./Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs && sha256sum -c SHA256SUMS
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
