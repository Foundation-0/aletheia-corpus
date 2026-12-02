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
- siliqwen
- research
---

# SiliQwen-3.0 (`ahrazzle/SiliQwen-3.0`)

Ultra-low-bit `Qwen2.5-1.5B-Instruct` release combining the verified `4.7304 bpw` mixed U-1 + MXFP8 `.slqw v2` weight container (`siliqwen_2.0_u1_mxfp8.slqw`, `0.0s` weight repack reuse) with **exact `0-bpw` Linear-RoPE `k_bias` separation** and **zero-calibration `H_8 x Had.16.3` / `V720-64B` KV compression** inside a zero-dynamic-allocation `sm_86` bare-metal CUDA engine.

All claims, metrics, and gates in this release are anchored to deterministic `PREREGISTRATION`, live RTX 3080 Laptop GPU (`8192 MiB`) verification logs, `verification_receipt.json`, and `SHA256SUMS`.

## Overview & Key Properties

- **Base Model & Revision:** [`Qwen/Qwen2.5-1.5B-Instruct`](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct) (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`)
- **Inherited License:** `apache-2.0` ([Upstream LICENSE](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/blob/main/LICENSE), local copies in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt))
- **Root Config Parity:** Root [`config.json`](./config.json) preserves all `19` core architectural fields from `Qwen/Qwen2.5-1.5B-Instruct` verbatim (`rope_theta: 1000000.0`, `max_position_embeddings: 32768`, `bos_token_id: 151643`, `eos_token_id: 151645`, `tie_word_embeddings: true`), eliminating long-context RoPE configuration drift.
- **Weight Representation (`siliqwen_2.0_u1_mxfp8.slqw`, `912,714,688 B`):** `197` linear tensors (`183` U-1 `4.5 bpw` + `14` MXFP8 `8.25 bpw`) protected by Hamming `(72,64)` SECDED (`255,950,400` protected words, live `B=1` & `B=16` pre-commit DED rollback) and IRIS FMIX32 step/full integrity digests.
- **Exact `0-bpw` `k_bias` Separation:** Qwen2 attention carries large `k_proj.bias` vectors (`~5-30` magnitude). Because RoPE is linear (`RoPE(k + b_k) = RoPE(k) + RoPE(b_k)`), rotating and quantizing **only** `W_k * h` (`k_bias` excluded from KV cache) and evaluating `q_rot^T RoPE(b_k)` on the query side preserves full long-context retrieval at **zero** extra KV bits.
- **KV Profiles:**
  - `h8_had163_3b3b` (default): `3.0625 bpw` (`5.22x` vs BF16), `49 B / head` (48 B packed 3b + 1 B `E4M3FN` scale), `H_8 x Had.16.3` rotation + N(0,1) Lloyd-Max centroids. Fits `B=1 @ 128K` in **`1686.44 MiB`** static arena (`2076.06 MiB` live VRAM) and `B=16 @ 32K` in **`3744.44 MiB`** static arena (`4134.06 MiB` live VRAM) on an 8 GiB GPU.
  - `h8_had163_3b2b`: `2.5625 bpw` (`6.24x` vs BF16), `49 B` K / `33 B` V (`E5M2` scale).
  - `v720_64b`: `4.000 bpw` (`4.00x` vs BF16), optional E8 spherical `V720` codebook + `E3M3` radial quantizer.

## Quickstart: Download & Integrity Verification

```bash
hf download ahrazzle/SiliQwen-3.0 --local-dir ./SiliQwen-3.0
cd ./SiliQwen-3.0
sha256sum -c SHA256SUMS
python3 -I -B run_siliqwen3_inference.py --model-dir . --verify
```

Explicit inference (requires `torch` + `transformers`; pass `--device cpu` if running explicit CPU fallback without CUDA):

```bash
python3 -I -B run_siliqwen3_inference.py \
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
| **SiliQwen-3.0 `h8_had163_3b3b`** | **`3.0625`** | **`10.847`** | **`1.3135`** | **`40/40 (100.0%)`** | **`75.00%`** |
| SiliQwen-3.0 `h8_had163_3b2b` | `2.5625` | `12.041` | `--` | `40/40 (100.0%)` | `70.67%` |
| SiliQwen-3.0 `v720_64b` | `4.0000` | `10.779` | `--` | `40/40 (100.0%)` | `75.33%` |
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

- Companion source repository: [Moissanite-Labs/siliqwen](https://github.com/Moissanite-Labs/siliqwen)
- Full verification receipt: [`verification_receipt.json`](./verification_receipt.json)
- Cryptographic manifest: [`SHA256SUMS`](./SHA256SUMS)
