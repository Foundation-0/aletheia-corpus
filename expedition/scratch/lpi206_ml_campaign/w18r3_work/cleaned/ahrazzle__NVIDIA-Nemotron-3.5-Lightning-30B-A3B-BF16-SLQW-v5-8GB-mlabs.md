---
license: other
license_name: openmdw-1.1
license_link: https://huggingface.co/nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16/blob/a9904d24bcc1d289a1950fa9d2b978c47cf903b9/LICENSE
base_model:
- nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16
base_model_relation: quantized
library_name: custom-cuda
pipeline_tag: text-generation
tags:
- vertical
- slqw-v5
- quantized
- 8gb-vram
---

# NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs

## In plain words

Nemotron-3.5 30B-A3B v2 is a compressed copy of NVIDIA's Nemotron-3.5-Lightning-30B-A3B-BF16, a text generation model that reads a prompt and writes a continuation. It is built from the upstream weights, repacked into one `.slqw v5` archive of 8.2218 GiB that aims to run inside 8 GiB of GPU memory and 31 GiB of host RAM. It is meant for people who want a 30B-class hybrid model on a small GPU. It is not for images, video or audio: the 270 upstream mtp tensors were dropped, so it is text-only. The model mixes three kinds of layers (Mamba-2 state-space, grouped-query attention and a mixture-of-experts feed-forward with 128 experts, 6 active per token), so running it needs a CUDA runtime that understands the `.slqw` format and all three layer types. The honest trade-off is precision loss from compression: zero-shot dequantization measured a minimum SQNR of 9.9361 dB, and full-model perplexity, accuracy, speed and real 8 GiB GPU behaviour remain unverified.

| Quick read | Result |
| :--- | :--- |
| Base model | `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` |
| Archive size | 8.2218 GiB (`8,828,064,384 B`) |
| Target hardware | 8 GiB VRAM, 31 GiB host RAM |
| Context | 65536 tokens (unverified) |
| Quality (dequantization SQNR) | min 9.9361 dB, quantized-only mean 15.2314 dB |
| Speed, energy | Not recorded |
| Licence | openmdw-1.1 |

### What is new here, in simple terms

- **Hybrid layer stack:** 23 Mamba-2 layers, 23 mixture-of-experts layers and 6 attention layers alternate. Mamba-2 is a state-space layer that scans the sequence in one pass instead of comparing every token with every other, which is cheaper on long inputs.
- **Sparse experts:** only 6 of 128 experts run per token, so most compressed weights stay idle. Each expert is a small feed-forward network with ReLU^2 activations.
- **Grouped-query attention:** the 6 attention layers share key and value heads across several query heads, which saves memory.
- **`E8_H64` and `D4_SHIFT256_H64` codecs:** these round groups of numbers onto the E8 and D4 lattices, regular grids that pack points densely (like stacked oranges), then store which grid point was chosen plus one scale byte. Attention and sensitive tensors keep more precision than the MLP and expert weights.
- **`FP32_RAW`:** 214 small or sensitive tensors, such as norms, are kept exact.
- **mtp stripping:** the upstream multi-token-prediction head is removed, keeping the archive to the main text model.


`nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (pinned upstream commit `a9904d24bcc1d289a1950fa9d2b978c47cf903b9`) is packed here into a single `.slqw v5` binary archive (8.2218 GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. 23 Mamba-2 + 23 ReLU^2 MoE + 6 GQA hybrid; bundles the upstream OpenMDW-1.1 agreement and NVIDIA copyright notice verbatim in LICENSE and NOTICE_UPSTREAM_LICENSE.txt. Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (`a9904d24bcc1d289a1950fa9d2b978c47cf903b9`) |
| Archive file | `*.slqw` (`8,828,064,384 B`, `8.2218 GiB`) |
| Archive SHA-256 | `2d0beb8688abfe9beef598209b29632ab045340c260fea59300caffb50b1cae1` |
| Header geometry (Layers / Hidden / Vocab) | `52` / `2688` / `131072` |
| Tensors packed / stripped | `6,243` packed / `270` stripped (mtp) |
| Active codec histogram | `D4_SHIFT256_H64`: 5934, `E8_H64`: 95, `FP32_RAW`: 214 |
| Embedding / LM head codecs | `E8_H64` / `E8_H64` |
| Linear codecs (Sensitive / MLP / MoE) | `E8_H64` / `D4_SHIFT256_H64` / `D4_SHIFT256_H64` (`128` experts, top-`6`) |
| Block storage rates (incl. scale byte) | `D4_4D4STAR_H64`: `1.5625` bpw (`25 B / 128`); `D4_SHIFT256_H64`: `2.125` bpw (`17 B / 64`); `E8_H64` & `E8_PLE_OFFLINE`: `4.125` bpw (`33 B / 64`); `MXFP8_G32`: `8.25` bpw (`33 B / 32`) |
| Target runtime context / KV mode *(unverified in Stage-2)* | `65536` tokens / `nvfp4` |
| Inherited license | `other` (`openmdw-1.1`) — full text in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt) |

## Getting Started

Pull the complete repository so `config.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, and `SHA256SUMS` stay alongside the binary archive:

```bash
hf download ahrazzle/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs --local-dir ./NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs
cd ./NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs && sha256sum -c SHA256SUMS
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

Standalone CPU verification checked `.slqw v5` binary header geometry, payload CRC-32 and SHA-256, `SHA256SUMS` parity, and zero-shot dequantization SQNR against pinned upstream safetensors weights (`stage2_sqnr_receipt.json`, SHA-256 `ccf52af7c16840621685e0051bf248b3b914d49f278137da522d1f291a754023`). Across `4` non-scalar checked tensors covering every active archive codec (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`), minimum SQNR is `9.9361 dB` (calibrated floor `>= 8.0 dB`), quantized-only mean SQNR is `15.2314 dB` (calibrated floor `>= 12.00 dB`, computed strictly without `FP32_RAW`), `FP32_RAW` exactness min SQNR is `99.0000 dB` (`>= 60.0 dB`), and overall mean SQNR is `36.1736 dB`, with zero non-finite values. Full-model causal LM perplexity (NLL/PPL), `K=1` LoRA recovery, and 8 GiB Ampere GPU execution remain `NOT_RUN_IN_STAGE2` and are deferred to full-model runtime evaluation.

| Codec | Tensor | Full Shape (Sampling) | Sampled / Total Elems | SQNR (dB) | RMSE | Max Abs Err |
| --- | --- | --- | :---: | :---: | :---: | :---: |
| `E8_H64` | `backbone.layers.3.mixer.gate.weight` | `128x2688` (`full`) | `344,064 / 344,064` (`100.00%`) | `17.8878` | `0.007685` | `0.046387` |
| `FP32_RAW` | `backbone.layers.4.norm.weight` | `2688` (`full`) | `2,688 / 2,688` (`100.00%`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `backbone.layers.3.mixer.experts.100.down_proj.weight` | `2688x1856` (`strided_first_mid_last`) | `261,696 / 4,988,928` (`5.25%`) | `9.9361` | `0.005857` | `0.030273` |
| `E8_H64` | `backbone.layers.6.mixer.gate.weight` | `128x2688` (`full`) | `344,064 / 344,064` (`100.00%`) | `17.8704` | `0.006494` | `0.035645` |

## Scope & Limitations

- **Text-only modality scope:** 270 upstream mtp tensors were omitted during `.slqw v5` packing; this checkpoint is text-only and does not accept image, video, or audio inputs or run omitted auxiliary heads.
- **Unverified runtime & downstream metrics:** Weight quantization trades parameter precision for memory footprint; full-model causal LM perplexity, task accuracy, `K=1` LoRA recovery, and 8 GiB Ampere VRAM fit/throughput are `NOT_RUN_IN_STAGE2` and depend on both the runtime kernel implementation and prompt distribution.
- **Upstream licensing:** All redistributed weights remain governed by the upstream license bundled in `LICENSE` and summarized in `NOTICE_UPSTREAM_LICENSE.txt` (https://huggingface.co/nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16/blob/a9904d24bcc1d289a1950fa9d2b978c47cf903b9/LICENSE).
