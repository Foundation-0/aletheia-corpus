---
license: apache-2.0
base_model: Qwen/Qwen2.5-1.5B-Instruct
language:
- en
library_name: custom
tags:
- quantization
- ternary
- mxfp8
- kv-cache
- hadamard
- cuda
- sm86
- qwen
- research
- research-iteration
---

# Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs is an ultra-low-bit inference release of Qwen2.5-1.5B-Instruct, a 1.5 billion parameter chat model, that reuses the `4.7304` bits-per-weight weight file from Moissanite Qwen 2.0 and adds two things on top: a way to keep the attention key bias out of the compressed cache at no extra cost, and a key/value cache compressed to 3 bits without any calibration data. The key-bias trick works because rotary position encoding is linear, so rotating only the key projection and applying the bias on the query side is mathematically identical, and the ablation shows it is the difference between `40/40` and `0/40` retrieval. It is for researchers checking low-bit `KV` cache quality and bare-metal `sm_86` CUDA execution, not for production serving, and it runs through a custom engine in Moissanite-Labs/qwen with a Python verification path. Running it needs an `sm_86` GPU with 8 GiB (an RTX 3080 Laptop was used), where `B=1` at 128K context fits in a `1686.44 MiB` static arena (`2076.06 MiB` live). The honest trade-off: at `3.0625 bpw` the cache keeps `40/40` Passkey retrieval and actually improves `GSM8K` NLL to `1.3135` over the `1.3236` `BF16` baseline, but `WikiText-2` perplexity rises from `9.708` to `10.847`, `ARC-Easy` falls from `77.00%` to `75.00%`, and the preregistered throughput targets (`187.90` vs `190 tok/s`, `1263.09` vs `1300 tok/s`) and tight logit-cosine thresholds (`0.9055`/`0.9533` vs `0.9995`) were missed and disclosed as such.

| Quick read | Result |
| :--- | :--- |
| Base model | `Qwen/Qwen2.5-1.5B-Instruct` |
| Weights on disk | `912,714,688 B` (mixed `U-1` + `MXFP8`, `4.7304 bpw`) |
| Hardware | `sm_86` GPU, 8 GiB (RTX 3080 Laptop measured) |
| Memory | `1686.44 MiB` arena at `B=1 @ 128K`; `3744.44 MiB` at `B=16 @ 32K` |
| KV cache | `3.0625 bpw` (`5.22x` vs `BF16`) default; `2.5625` (`6.24x`); `4.000` (`V720`) |
| Speed | `187.90 tok/s` (`B=1`, `t=128`); `1263.09 tok/s` (`B=16`) |
| Quality vs `BF16` | `WT2` PPL `10.847` vs `9.708`; `GSM8K` NLL `1.3135` vs `1.3236` |
| Retrieval | `40/40` (`100.0%`) Passkey; `0/40` without the `k_bias` separation |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Exact `0-bpw` key-bias separation.** Rotary position encoding is linear, so rotating a key plus its bias equals the rotated key plus the rotated bias. The release stores only the rotated, quantized key and adds the rotated bias on the query side, so the bias costs no cache bits at all. It is like leaving the label off the parcel and checking it at the door.
- **Zero-calibration `KV` quantization.** Cached keys and values are rotated by `H_8 x Had.16.3` and rounded with Lloyd-Max levels derived from a standard normal distribution, so no calibration dataset is needed. The rotation spreads the values out, like shaking a jar of mixed sizes before measuring.
- **`V720` spherical codebook (optional).** A `4.000 bpw` profile that snaps each value vector to a point on a fixed spherical codebook with a separate radius code, trading bits for shape accuracy.
- **Reused, verified `.slqw v2` container.** The weights are the same `912,714,688 B` file as Moissanite Qwen 2.0, with inline `Hamming(72, 64)` SECDED over `255,950,400` words and `IRIS` step and full digests.
- **Static arena with fail-closed guards.** Memory is sized up front with `0 B` of dynamic allocation over `1,000` decode steps, and an out-of-range position is trapped rather than read.

Code and technical detail: [qwen](https://github.com/Moissanite-Labs/qwen) for the `KV` compression, `.slqw v2` format and `sm_86` engine.


Ultra-low-bit `Qwen2.5-1.5B-Instruct` release combining the verified `4.7304 bpw` mixed U-1 + MXFP8 `.slqw v2` weight container (`*.slqw`, `0.0s` weight repack reuse) with **exact `0-bpw` Linear-RoPE `k_bias` separation** and **zero-calibration `H_8 x Had.16.3` / `V720-64B` KV compression** inside a zero-dynamic-allocation `sm_86` bare-metal CUDA engine.

All claims, metrics, and gates in this release are anchored to deterministic `PREREGISTRATION`, live RTX 3080 Laptop GPU (`8192 MiB`) verification logs, `verification_receipt.json`, and `SHA256SUMS`.

## Overview & Key Properties

- **Base Model & Revision:** [`Qwen/Qwen2.5-1.5B-Instruct`](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct) (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`)
- **Inherited License:** `apache-2.0` ([Upstream LICENSE](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/blob/main/LICENSE), local copies in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt))
- **Root Config Parity:** Root [`config.json`](./config.json) preserves all `19` core architectural fields from `Qwen/Qwen2.5-1.5B-Instruct` verbatim (`rope_theta: 1000000.0`, `max_position_embeddings: 32768`, `bos_token_id: 151643`, `eos_token_id: 151645`, `tie_word_embeddings: true`), eliminating long-context RoPE configuration drift.
- **Weight Representation (`*.slqw`, `912,714,688 B`):** `197` linear tensors (`183` U-1 `4.5 bpw` + `14` MXFP8 `8.25 bpw`) protected by Hamming `(72,64)` SECDED (`255,950,400` protected words, live `B=1` & `B=16` pre-commit DED rollback) and IRIS FMIX32 step/full integrity digests.
- **Exact `0-bpw` `k_bias` Separation:** Qwen2 attention carries large `k_proj.bias` vectors (`~5-30` magnitude). Because RoPE is linear (`RoPE(k + b_k) = RoPE(k) + RoPE(b_k)`), rotating and quantizing **only** `W_k * h` (`k_bias` excluded from KV cache) and evaluating `q_rot^T RoPE(b_k)` on the query side preserves full long-context retrieval at **zero** extra KV bits.
- **KV Profiles:**
  - `h8_had163_3b3b` (default): `3.0625 bpw` (`5.22x` vs BF16), `49 B / head` (48 B packed 3b + 1 B `E4M3FN` scale), `H_8 x Had.16.3` rotation + N(0,1) Lloyd-Max centroids. Fits `B=1 @ 128K` in **`1686.44 MiB`** static arena (`2076.06 MiB` live VRAM) and `B=16 @ 32K` in **`3744.44 MiB`** static arena (`4134.06 MiB` live VRAM) on an 8 GiB GPU.
  - `h8_had163_3b2b`: `2.5625 bpw` (`6.24x` vs BF16), `49 B` K / `33 B` V (`E5M2` scale).
  - `v720_64b`: `4.000 bpw` (`4.00x` vs BF16), optional E8 spherical `V720` codebook + `E3M3` radial quantizer.

## Quickstart: Download & Integrity Verification

```bash
hf download ahrazzle/Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs --local-dir ./Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs
cd ./Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs
sha256sum -c SHA256SUMS
python3 -I -B *_inference.py --model-dir . --verify
```

Explicit inference (requires `torch` + `transformers`; pass `--device cpu` if running explicit CPU fallback without CUDA):

```bash
python3 -I -B *_inference.py \
  --model-dir . \
  --kv-mode h8_had163_3b3b \
  --prompt "Explain why RoPE is linear over key bias separation:" \
  --device cuda:0
```

## Measured Benchmarks & Honest Gate Disclosures (RTX 3080 Laptop GPU, 8192 MiB)

All checks ran under strict disjoint evaluation splits (`WT2` `16x2048` with explicit `BOS=151643`, `GSM8K` `64x<=256`, `ARC-Easy` `300` items, `Passkey` NIAH `40` items across `1K..2K` (lengths `[1024, 2048]`)).

| Model / KV Arm | KV BPW | `WT2` PPL (`L=2048`) | `GSM8K` NLL | Passkey (`N=40`) | `ARC-Easy` (`N=300`) |
|---|---:|---:|---:|---:|---:|
| `Qwen2.5-1.5B-Instruct` BF16 (`bf16` KV) | `16.0000` | `9.708` | `1.3236` | `40/40 (100.0%)` | `77.00%` |
| `.slqw v2` + `bf16` KV | `16.0000` | `10.140` | `1.3303` | `40/40 (100.0%)` | `75.33%` |
| **Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs `h8_had163_3b3b`** | **`3.0625`** | **`10.847`** | **`1.3135`** | **`40/40 (100.0%)`** | **`75.00%`** |
| Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs `h8_had163_3b2b` | `2.5625` | `12.041` | `--` | `40/40 (100.0%)` | `70.67%` |
| Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs `v720_64b` | `4.0000` | `10.779` | `--` | `40/40 (100.0%)` | `75.33%` |
| Causal Ablation (`k_bias_mode="none"`: unseparated, `b_k` folded directly into quantized KV without 0-bpw separation, `3b3b`) | `3.0625` | `26464.503` | `--` | `0/40 (0.0%)` | `--` |
| Causal Ablation (`wrong k_bias`, `3b3b`) | `3.0625` | `64368.240` | `--` | `0/40 (0.0%)` | `--` |

### CUDA Kernel, Arena, Throughput, & Parity Telemetry

- **SASS Audit (`bench` / `.o` / `.so`, `62` `sm_86` kernels each):** `<= 48` registers (`ptx_max_reg=48`, `cuobj_max_reg=48`), `0 B` stack, `0 B` local, `0 B` spill, `0` `LDL`/`STL`.
- **Static Arena & Zero Dynamic Allocation (`0 B` delta over `1,000` steps):**
  - `B=1 @ 128K` (`3b3b`): `1686.44 MiB` layout (`2076.06 MiB` live VRAM), `pos=32767` & `pos=131071` verified, `pos=131072` trapped.
  - `B=16 @ 32K` (`3b3b`): `3744.44 MiB` layout (`4134.06 MiB` live VRAM), live `pos=32767` verified; `B=16 @ 128K` cleanly rejected pre-allocation.
- **Throughput (`100 Hz` NVML-instrumented, `0` unknown throttle bits):**
  - `B=1, t=128`: `187.90 tok/s` (`3b3b`) vs `203.01 tok/s` (`bf16`), `187.61 tok/s` (`3b2b`), `158.07 tok/s` (`v720`).
  - `B=16, t=128`: `1263.09 tok/s` (`3b3b`) vs `1434.90 tok/s` (`bf16`), `1288.77 tok/s` (`3b2b`), `1273.53 tok/s` (`v720`).
  - `B=1, t=16384`: `45.28 tok/s` (`3b3b`) / `47.29 tok/s` (`3b2b`) vs `80.75 tok/s` (`bf16`).
- **CUDA-vs-Python `.slqw` Parity (`3b3b`):** Held-out `16x64` `|dNLL| = 0.032682` (last-step cosine `0.976616`); `B=1` `min_cos = 0.905509` (`54/64` top-1), `B=16` `min_cos = 0.953302` (`768/1024` top-1); `bf16` `B=1` `min_cos = 0.996911` (`61/64` top-1).
- **Honest Preregistered Gate Disclosure (`HONEST_PARTIAL_KILL_GATE_DISCLOSURE`):** Quality/needle/ARC-Easy, static 8 GiB `128K`/`B=16@32K` arena, Bartleby config parity, SASS zero-spill, SECDED/DED rollback, and IRIS/BOS traps all **PASS**. Strict preregistered throughput targets (`187.90` vs `190 tok/s`, `1263.09` vs `1300 tok/s`, plus `1.78x` decode speed trade-off at `16K`) and tight BF16-vs-FP32 logit-cosine thresholds (`0.9055`/`0.9533` vs `0.9995`) miss cleanly and are reported verbatim without post-hoc threshold adjustment.

## Energy Efficiency & Power Profile

**Energy Provenance Status:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED`

All telemetry in `verification_receipt.json` reports instantaneous GPU NVML board power & temperature metadata purely for hardware stability verification (`99.98 Hz` continuous sampling, `0` unknown throttle bits). Absolute `W` / `J/tok` / `Wh` hardware efficiency claims are **explicitly omitted** on this uncontrolled mobile thermal/TDP platform.

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Companion Source & Integrity Files

- Companion source repository: [Moissanite-Labs/qwen](https://github.com/Moissanite-Labs/qwen)
- Full verification receipt: [`verification_receipt.json`](./verification_receipt.json)
- Cryptographic manifest: [`SHA256SUMS`](./SHA256SUMS)
