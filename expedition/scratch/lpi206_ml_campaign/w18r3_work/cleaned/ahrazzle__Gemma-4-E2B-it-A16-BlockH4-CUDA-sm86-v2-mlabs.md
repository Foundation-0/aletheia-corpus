---
library_name: custom-cuda
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
pipeline_tag: text-generation
base_model:
  - google/gemma-4-E2B-it
language:
  - en
tags:
  - gemma
  - moissanite-labs
  - aletheia
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - cuda-sm86
  - zero-spill
  - gemma4
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Moissanite Quant Flagships</a> |
  <a href="https://github.com/Moissanite-Labs/gemma">GitHub</a> |
  <a href="https://ai.google.dev/gemma/docs/gemma_4_license">License</a>
  <br>
  <b>License</b>: <a href="https://ai.google.dev/gemma/docs/gemma_4_license">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs

## In plain words

Moissanite Gemma V2 is the second-generation bare-metal inference engine for Gemma-4-E2B-it, a text-only export of the Gemma 4 instruction model, paired with the same packed weight archive as before. It runs in C++20 and CUDA with no Python, PyTorch, `transformers` or `cuBLAS` at decode, and its logits match an FP32 reference to `3.042e-4`. It is for people deploying this model on an Ampere GPU who want exact numerics, a fixed memory budget and better speed than Moissanite Gemma 1.0, not a training framework. It runs on one consumer GPU, an NVIDIA RTX 3080 Laptop, fitting a 128K context in `2.10 GiB` of allocated VRAM with no dynamic allocation. The honest trade-off: it lifts `B=1` decode to `151.39 tok/s` (`+11.14%`) and `B=16` to `941.61 tok/s` (`+6.58%`) at `79.82 W`, though the runs remain single-laptop measurements marked `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

| Quick read | Result |
| :--- | :--- |
| Size | `2,094,062,080 B` archive (`1.95 GiB`) |
| Built from | `google/gemma-4-E2B-it` (text decoder) |
| Hardware | One Ampere GPU, RTX 3080 Laptop, `2.10 GiB` at `128K` |
| Runtime | C++20/CUDA only, no Python, PyTorch or cuBLAS at decode |
| Speed | `151.39 tok/s` at `B=1`, `941.61 tok/s` at `B=16` |
| Gain over 1.0 | `+11.14%` at `B=1`, `+6.58%` at `B=16` |
| Parity | `3.042e-4` max logit error at `B=1 K=1`, `6/6` top-1 |
| Power | `79.82 W`, `0.5323 J/tok` at `B=1` |
| License | Apache 2.0, inherited from gemma-4-E2B-it |

### What is new here, in simple terms

- **Occupancy-scaled attention**: the attention work is split into `16` pieces so the GPU stays busy, like opening more checkout lanes at a busy shop.
- **Exact integer dot products**: activations split into three limbs in base 128 are multiplied exactly, so the result matches the reference math instead of drifting.
- **Fused norm and rounding**: normalization and lattice rounding happen in one pass with `0`-ULP error.
- **Tensor Core batched path**: batched work runs on the GPU's matrix units in FP16 pairs.
- **Stronger error-correcting code**: a full 64-bit `Hamming(72, 64)` code heals one-bit errors in place and rolls back two-bit errors, with an IRIS canary that traps poisoned inputs.
- **Outlier guard and loop damping**: four extreme channels are masked and the loop update is orthogonalized, keeping the `K=3` contraction at `0.4844`, below `0.618`.

Code and technical detail: [Moissanite-Labs/gemma](https://github.com/Moissanite-Labs/gemma) for the engine, packer and verifier.

**Moissanite Gemma V2** (`ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs`) is the second-generation **Anchor-Free Bare-Metal C++20/CUDA `sm_86`** flagship release of [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it), pairing a **`47`-kernel zero-spill Ampere inference engine** (`<= 48` registers, `0 B` stack frame, `0 B` register spills, `0` SASS `LDL`/`STL` verified on both the standalone binary and the shared kernel library) with the bit-identical `[16, 11, 4]` Extended Hamming `A_16 Block-H4` (`4.5 bpw`, `g=32`) `gemma4_formb_g32.slgb` archive (`0.0 s` repack reuse). With zero Python, PyTorch, `transformers`, or `cuBLAS` dependencies at decode runtime, Moissanite Gemma V2 lifts single-stream decode to **`151.39 tok/s` (`B=1 K=1`, `+11.14%` vs. Moissanite Gemma 1.0, `0.5323 J/tok` / `1.879 tok/J` @ `79.82 W`)** and batched Tensor Core decode to **`941.61 tok/s` (`B=16 K=1`, `+6.58%` vs. Moissanite Gemma 1.0, `0.0852 J/tok` / `11.735 tok/J` @ `79.83 W`)**, fitting `128K` context in **`2,154.83 MiB` (`2.10 GiB`)** exact allocated VRAM (`2,158.80 MiB` incl. `P4`/`P6`/`P8` ECC72 layout, `0 B` dynamic allocation over `1,000` steps) with full `FP32` parity (`3.042e-4` `6/6` at `B=1 K=1`, `3.128e-4` `6/6` non-vacuous `LoopCD`, `4.873e-4` `6/6` at `K=3`, `3.196e-4` `48/48` at `B=16`).

This release introduces five **key architectural, numerical, and systems advances**:

* **`151.39 tok/s` `B=1` (`+11.14%`) & `941.61 tok/s` `B=16` (`+6.58%`) Zero-Spill `47`-Kernel Engine** – Exact `int32_t` 3-limb radix-128 **`dp4a22`** GEMVs, `SPLIT_T = 16` occupancy-scaled attention (`attention_kv_split_sm86<16>`), parallel `stageA+stageB` `D=1536` `0`-ULP RMSNorm + `H_4` quantization (`norm_b1_v2`), SMEM-cached GeGLU + 2-row `Split-K=8` `down_proj`, and FP16-pair `64x16 K=64` Split-K `mma.sync.m16n8k16` Tensor Core GEMMs lift throughput to **`151.39 tok/s`** (`B=1 K=1`, `152.28 tok/s` advancing pos), **`118.75 tok/s`** (`B=1 K=2`), **`129.34 tok/s`** (`B=1` live Adaptive `mean K=1.601`), **`941.61 tok/s`** (`B=16 K=1`), and **`740.94 tok/s`** (`B=16 K=2`)—all across `47/47` CUDA kernels strictly at `<= 48` registers with `0 B` stack/local memory and `0` `LDL`/`STL`.
* **`2,154.83 MiB` Static `128K` Allocation, Live `Hamming(72, 64)` SECDED + `IRIS`, & Exact `FP32` Parity** – Fits `128K` `BF16` KV-cache context (`pos = 131071` verified live) in **`2,154.83 MiB`** (`2,259,499,660 B`, plus `+3.97 MiB` `P4`/`P6`/`P8` delta -> `2,158.80 MiB <= 2,457.6 MiB`; `p5_128k_off = 811,597,824 B` verified `true`; whole-device `cudaMemGetInfo = 2,334.94 MiB`) with **`0 B` dynamic allocation** over `1,000` decode steps, `0` uninjected `SECDED`/`IRIS` trips across **`27/27` live `check_iris=true` runs** (`3/3 + 1/1` SEC in-place healed `0.0` diff, `3/3` DED traps, `1/1` golden-trace IRIS trap), `+1.17%` PLE DMA stall, `+2.00%` hoisted `256 B` Woodbury–Cayley hub steering overhead (`wb_err = 1.192e-7`), and full `FP32` `.slgb` parity (`3.042e-4` `6/6` `B=1 K=1`; `3.128e-4` `6/6` non-vacuous `LoopCD`; `4.873e-4` `6/6` `K=3`; `3.196e-4` `48/48` `B=16`).
* **Residual Outlier Guard (`{438, 1295, 221, 850}`), Live U-4 Persistence (`rho_cuda = 0.00202`), & `LoopCD-Hidden`** – Masks the empirically profiled top-4 residual outlier dimensions (`dim 438: 141.0`, `1295: 96.0`, `221: 85.5`, `850: 67.0`) in `FP32` inside `LoopCD-Hidden` (`w* = -0.600` calibrated on disjoint `wt2_val`/`cd_train`/`gsm_train` splits, persisted live into CUDA with `u4_alpha_norm = 0.01750`, `rho_cuda = 0.002023 > 0`) and clean-band Adaptive halting (`tau_sr = 1.0041`, `tau_cos = 0.3010`), lowering uniform token-weighted `GSM8K test` NLL from `2.1174` (`K=1`) to **`2.0493`** (`delta = -0.0747` paired ex, `perm_p = 9.999e-5`) and uniform token-weighted `Adaptive` NLL to **`2.0688`** (`GSM8K test`) / **`5.8571`** (`WT2 test`, `delta = -0.0082`, `perm_p = 1.0`).
* **Full-Matrix `K=3` Double Gram–Schmidt QR Contraction (`rho_damped_token_max = 0.4844 < 0.618`, `leak = 1.118e-7`)** – Independent per-token two-pass Gram–Schmidt orthogonalization (`gamma_k3 = 0.30`, zero norm clamping) cuts `53L` (`0 B`-KV) pass-3 subspace projection leak across the full batch from `2.831e-7` (single-GS) to **`1.118e-7`** (`<= 1.0e-6`) while contracting unclamped `rho_raw_batch_median_max = 0.7286` (`token max 1.6195`) down to `rho_damped_batch_median_max = 0.2157` and **`rho_damped_token_max = 0.4844`** (`< 0.6180`).
* **`Sloane Had.16.3` (`-30.53%` PPL) & Measured Pure-$\mathbb{Q}$ Pareto-BPW Findings** – Exact rational (`fractions.Fraction`) verification (`3/3` orthogonal transforms) and live `g=32` INT4 ablation across all `277` quantized tensors establish **`Sloane Had.16.3`** cuts `WT2 test` PPL by **`-30.53%`** (`397.41 -> 276.06`) and `GSM8K` NLL by `-0.1015` nats vs. `Block-H4`, while measured per-tensor MSE Pareto-BPW over `{3.125bpw_g128, 4.125bpw_g128, 4.500bpw_g32, 16.000bpw_bf16}` (`cap = 1,282,203,648 B`) confirms uniform **`4.500 bpw`** is already MSE-minimal (`0.0000%` delta, `within_cap = true`). `repack_triggered = false` (`0.0 s` repack) preserves bit-identical `gemma4_formb_g32.slgb`.

## **Models Overview**

Every 16-element weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16, 11, 4]}$ is rotated by an order-4 Walsh–Hadamard transform (`Block-H4`) and packed into `4`-bit two's-complement nibbles (`[-8, 7]`) at group size `g=32` (`16 B` packed codewords + `2 B` IEEE `FP16` scale = `4.5 bpw`). At load time, the standalone C++20/CUDA engine ([`Moissanite-Labs/gemma`](https://github.com/Moissanite-Labs/gemma)) links strictly standard OS/CUDA runtime libraries (`0` Python, PyTorch, `transformers`, or `cuBLAS` anchors) and enforces `bos_token_id = 2` across all batch rows, IEEE CRC-32 header checksums, and structural `0`-dead-KV validation before launching static-arena CUDA Graphs.

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it) (`35` text layers, `20` `KVSharing` upper layers `L15..L34`, `L25..L33` `0 B`-KV loop `K in {1, 2, 3}`, `vocab = 262,144`) |
| **Format & Engine** | Bare-metal `slgb-v1` archive + `47`-kernel V2 `sm_86` C++20/CUDA engine ([`Moissanite-Labs/gemma`](https://github.com/Moissanite-Labs/gemma), `<= 48` regs, `0 B` stack, `0 B` spill, `0` `LDL`/`STL`) |
| **Quantized Linear Coverage** | `276` live `A_16 Block-H4` (`g=32`, `4.5 bpw`) linears (`1,055,711,232 B`); `60` dead `L15..34` `(k_proj, v_proj, k_norm)` tensors omitted (`18,880,512` params) |
| **Error-Correcting Code** | Full 64-bit `Hamming(72, 64)` SECDED (non-fatal in-place 1-bit `SEC` heal, fatal 2-bit `DED` rollback) + `[16, 11, 4]` `0x11111111` LSB parity (`0` clean errors across `142,467,072` codewords) |
| **Archive Breakdown (`gemma4_formb_g32.slgb`)** | `2,094,062,080 B` (`1.95 GiB` / `2.09 GB`, bit-identical `0.0 s` reuse): `276` linears (`1.056 GB`) + `BF16` `embed_tokens` (`805.3 MB`) + `4.5 bpw` `lm_head` shadow (`226.5 MB`) + `262` `FP32` norms (`1.14 MB`) + `U-4` slot (`5.39 MB`) |
| **Static Runtime Memory Envelope** | **`2,154.83 MiB` (`2.10 GiB`)** exact allocated VRAM @ `128K` `BF16` KV context (`2,158.80 MiB` incl. `+3.97 MiB` `P4`/`P6`/`P8` ECC72 layout `<= 2,457.6 MiB`; **`0 B`** dynamic allocation over `1,000` steps; `cudaMemGetInfo = 2,334.94 MiB`, `pos = 131071` verified) |
| **Verified `.slgb` SHA-256** | `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` |

## **Benchmark Results & Pareto Evaluations**

### **1. Live RTX 3080 (`sm_86`) V2 CUDA Graph Throughput vs. Moissanite Gemma 1.0 (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)**

All CUDA Graph timings were measured live on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` whose measured live device-to-device `cudaMemcpy` bidirectional ceiling is **`357.64 GB/s`** (`178.82 GB/s` copy, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

| Batch & Depth (`K`) | `lm_head` Mode | Context (`T`) | V1 Baseline (`tok/s` / `ms`) | **V2 Measured (`tok/s` / `ms`)** | Speedup vs. V1 | Notes |
| :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| **`B=1`, `K=1` (`35L`)** | `4.5 bpw` shadow | `128` | `136.22` / `7.341` | **`151.39`** / **`6.606`** | **`+11.14%`** (`1.111x`) | `215.68 GB/s` effective (`152.28 tok/s` advancing pos) |
| `B=1`, `K=1` (`35L`) | `BF16` tied | `128` | `—` | `124.12` / `8.057` | `—` | `260.11 GB/s` (`111.23` in prior 33-kernel V1 release) |
| `B=1`, `K=1` (`35L`) | `4.5 bpw` shadow | `1024` | `—` | `137.47` / `7.274` | `—` | Full-window sliding+full KV (`113.98 -> 137.47`) |
| **`B=1`, `K=2` (`44L`)** | `4.5 bpw` shadow | `128` | `107.84` / `9.273` | **`118.75`** / **`8.421`** | **`+10.12%`** (`1.101x`) | `0 B` extra KV; live `U-4 + LoopCD-Hidden` `w=-0.60` |
| `B=1`, `K=2` (`44L`) | `BF16` tied | `128` | `—` | `102.19` / `9.786` | `—` | `0 B` extra KV (`91.50 -> 102.19`) |
| **`B=1`, `Adaptive`** | `4.5 bpw` shadow | `128` | `—` | **`129.34`** / **`7.731`** | Live CUDA (`mean K=1.601`) | Live `K in {1, 2}` CUDA hardware gating + live NVML |
| `B=1`, `K=3` (`53L`) | `4.5 bpw` shadow | `128` | `—` | `98.10` / `10.194` | `—` | `0 B` extra KV; Double-GS QR extrapolation |
| **`B=16`, `K=1` (`35L`)** | `4.5 bpw` shadow | `128` | `883.45` / `18.111` | **`941.61`** / **`16.992`** | **`+6.58%`** (`1.066x`) | `64x16 K=64` Split-K `mma.sync.m16n8k16` |
| `B=16`, `K=1` (`35L`) | `BF16` tied | `128` | `—` | `872.56` / `18.337` | `—` | `805.62` in prior 33-kernel V1 release |
| **`B=16`, `K=2` (`44L`)** | `4.5 bpw` shadow | `128` | `709.23` / `22.560` | **`740.94`** / **`21.594`** | **`+4.47%`** (`1.045x`) | `0 B` extra KV; live `U-4 + LoopCD-Hidden` `w=-0.60` |

*(Engine telemetry: `47` compiled kernels on both bench and `.so`, `max_regs = 48`, `0 B` stack, `0 B` local, `0` SASS `LDL`/`STL`, `dynamic_vram_delta_bytes_1k = 0 B`, `p5_128k_off = 811,597,824 B (verified=True)`, `exact_128k_alloc_mib = 2,154.83 MiB` / `arena_layout+ecc72 = 2,158.80 MiB` (`+3.97 MiB` `P4`/`P6`/`P8` delta) / `device_mem_info = 2,334.94 MiB`, `ple_dma_stall_pct = +1.17%`, `woodbury_overhead_pct = +2.00%`, `rho_cuda = 0.002023`, `secded_sec = 0`, `secded_ded = 0`, `iris_poisoned = 0`, `iris_live_verified = true (27/27 check_iris=true)`.)*

### **2. Numeric Parity vs. Independent `FP32` `.slgb` Dequantization Reference**

| Inference Path | Reference | Max Logit Error | Mean Logit Error | Top-1 Exact | Max Delta vs. `K=1` |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **`B=1` `K=1` `dp4a22` (`4.5 bpw` `lm_head`)** | `FP32` `.slgb` ref | **`3.042e-4`** (`3.0422e-4`) | `6.365e-5` | **`6/6`** | `—` |
| **`B=1` `K=2` `U-4 + LoopCD-Hidden` (`w=-0.60`)** | `FP32` `.slgb` ref | **`3.128e-4`** (`3.1281e-4`) | `7.002e-5` | **`6/6`** | `7.548` (non-vacuous) |
| **`B=1` `K=3` `Double-GS QR` (`53L`)** | `FP32` `.slgb` ref | **`4.873e-4`** (`4.8733e-4`) | `8.311e-5` | **`6/6`** | `23.977` |
| **`B=16` `K=1` `mma.m16n8k16` (`4.5 bpw` `lm_head`)** | `FP32` `.slgb` ref | **`3.196e-4`** (`3.1960e-4`) | `1.148e-5` | **`48/48`** | `—` |

### **3. Residual Outlier Guard, Live `U-4 + LoopCD-Hidden`, Adaptive `K in {1, 2}`, & `K=3` Double-GS QR**

Calibrated strictly BEFORE CUDA runtime on disjoint `wt2_val` (`8` chunks), `cd_train` (`64` items), and `gsm_train` (`64` items) splits (`loopcd_w* = -0.600`, `u4_alpha_norm = 0.01750`, `tau_sr = 1.004090`, `tau_cos = 0.300963`) and persisted live into the CUDA runtime (`rho_cuda = 0.002023 > 0`, `rho_cuda_layer_chain = 0.550184`), masking the profiled top-4 residual outlier channels (`dim 438: 141.0`, `1295: 96.0`, `221: 85.5`, `850: 67.0`; top-8 also includes `195: 65.5`, `1297: 49.25`, `393: 45.75`, `59: 43.25`) in `FP32`. Evaluated consistently with uniform token-weighted NLL denominators across held-out `WT2 test` (`N=16 x 256` tokens, explicit `bos=2`), `Countdown test` (`N=128`, disjoint seeds), and `GSM8K test` (`N=128`) on `google/gemma-4-E2B-it` `BF16` activations:

| Configuration / Arm | `WT2 test` NLL (`N=16`) | `Countdown test` NLL (`N=128`) | `GSM8K test` NLL (`N=128`) | Stability & Paired Statistics (`10,000` resamples) |
| :--- | :---: | :---: | :---: | :--- |
| `K=1` (`35L`) | `5.8654` | `1.0764` | `2.1174` | Baseline anchor |
| `K=2` Raw (`44L`, `0 B` KV) | `7.2333` | `1.5716` | `2.5902` | True chained `L25..L33` replay |
| `K=2 + U-4` (`r=16` ES) | `7.2326` | `1.5711` | `2.5901` | `u4_alpha_norm = 0.01750` |
| `K=2 + U-4 + LoopCD-Hidden` (`w=-0.600`) | `5.8993` | `1.0860` | **`2.0493`** | **`GSM8K`** delta `-0.0747` (`95% CI [-0.0876, -0.0623]`, **`perm_p=9.999e-5`**); `WT2` vs `K=2_raw` `-1.3340` (`perm_p=9.999e-5`) |
| **`Adaptive K in {1, 2}` (`mean K=1.430`)** | **`5.8571`** | `1.0822` | **`2.0688`** | Uniform token-weighted denominator (`WT2` delta `-0.0082`, `95% CI [-0.0265, +0.0017]`, `perm_p=1.0`) |
| **`K=3` Double-GS QR (`53L`, `0 B` KV)** | `7.3537` | `1.9309` | `2.8220` | Full-matrix `sgs_leak = 2.831e-7` -> **`dgs_leak = 1.118e-7`** (`<= 1e-6`); `gamma_k3=0.30`: `rho_damped_batch_median_max = 0.2157`, **`rho_damped_token_max = 0.4844`** (`< 0.618`) |

### **4. `Sloane Had.16.3` (`-30.53%` PPL) & Measured Pure-$\mathbb{Q}$ Pareto-BPW Ablation**

All `16x16` Hadamard transforms (`Block-H4 2x`, `Sylvester H_16`, `Sloane Had.16.3`) passed `3/3` exact rational (`fractions.Fraction`) orthogonality checks (`H @ H^T = 16 I`). Real measured per-tensor quantization MSE across all `277` Gemma-4 weight tensors over `{3.125bpw_g128, 4.125bpw_g128, 4.500bpw_g32, 16.000bpw_bf16}` (`cap = 1,282,203,648 B`) confirmed uniform `4.500bpw_g32` (`1,282,203,648 B`, `base_mse_sum = 9.1537e-6`, `mse_delta = +0.0000%`, `within_cap = true`) is already MSE-minimal inside the budget. Across `277` quantized tensors (`g=32` INT4 on `google/gemma-4-E2B-it`):

| Transform (`16x16`) | `277`-Tensor Weight SQNR (`dB`) | Weight `l_inf` | `WT2 test` PPL (NLL) | `Countdown test` NLL | `GSM8K test` NLL | Archive Gate |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `Block-H4` (Deployed `.slgb`) | `20.4050 dB` | `0.1123` | `397.41` (`5.9850`) | `1.0616` | `2.1692` | Kept bit-identical (`0.0 s` repack) |
| `Sylvester H_16` | **`20.4980 dB`** | `0.1243` | `316.73` (`5.7581`, `-20.30%`) | **`0.9628`** | `2.1366` | Ablation only (`sylvester_beats_all3=true`) |
| **`Sloane Had.16.3`** | `20.4972 dB` | `0.1406` | **`276.06`** (`5.6206`, **`-30.53%`**) | `1.0645` (`+0.0028`) | **`2.0677`** (`-0.1015`) | `repack_triggered=false` (did not beat `CD`) |

### **Energy Efficiency & Power Profile**

Measured live across ALL 7 arms (including live hardware `B=1 Adaptive`) on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` via `100 Hz` steady-clock (`std::this_thread::sleep_until`) `libnvidia-ml.so.1` sampling with trapezoidal energy integration over continuous `>= 1.2 s` CUDA Graph windows (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `0` uninjected SECDED/IRIS trips across `27/27` live IRIS-verified runs):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Samples / Rate / Throughput |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop (sm_86)` | **`B=1, K=1` (`g=32`, `T=128`)** | `79.82` (`79.820`) | **`0.5323`** (`0.532260`) | **`1.879`** (`1.87878`) | `0.03371` | `68 °C` | `152` @ `99.98 Hz` (`151.39 tok/s`) |
| `RTX 3080 Laptop (sm_86)` | `B=1, K=1` (`BF16` tied `lm_head`) | `79.84` (`79.844`) | `0.6432` (`0.643157`) | `1.555` (`1.55483`) | `0.02662` | `70 °C` | `120` @ `99.98 Hz` (`124.12 tok/s`) |
| `RTX 3080 Laptop (sm_86)` | `B=1, K=2` (`g=32`, `LoopCD-Hidden`) | `79.80` (`79.799`) | `0.6733` (`0.673262`) | `1.485` (`1.48531`) | `0.03348` | `70 °C` | `151` @ `99.99 Hz` (`118.75 tok/s`) |
| `RTX 3080 Laptop (sm_86)` | `B=1, Adaptive` (`live mean K=1.601`) | `79.64` (`79.642`) | `0.6128` (`0.612752`) | `1.632` (`1.63198`) | `0.03540` | `72 °C` | `160` @ `99.98 Hz` (`129.34 tok/s`) |
| `RTX 3080 Laptop (sm_86)` | **`B=16, K=1` (`g=32`, `T=128`)** | `79.83` (`79.827`) | **`0.0852`** (`0.085219`) | **`11.735`** (`11.7345`) | `0.03371` | `73 °C` | `152` @ `99.99 Hz` (`941.61 tok/s`) |
| `RTX 3080 Laptop (sm_86)` | `B=16, K=1` (`BF16` tied `lm_head`) | `79.88` (`79.885`) | `0.0916` (`0.091555`) | `10.922` (`10.9224`) | `0.02686` | `73 °C` | `121` @ `99.98 Hz` (`872.56 tok/s`) |
| `RTX 3080 Laptop (sm_86)` | `B=16, K=2` (`g=32`, `LoopCD-Hidden`) | `79.84` (`79.843`) | `0.1084` (`0.108377`) | `9.227` (`9.22704`) | `0.03372` | `73 °C` | `152` @ `99.98 Hz` (`740.94 tok/s`) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Standard NVML telemetry schema fields logged in `*_verification_receipt.json`: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `nvml_hz`.)*

## **Getting Started**

Download the verified `.slgb` archive (`gemma4_formb_g32.slgb`, bit-identical `2.09 GB` weight payload), tokenizer assets, V2 verification receipt, and checksums, and pair with the bare-metal V2 `sm_86` CUDA/C++20 runtime repository at [`Moissanite-Labs/gemma`](https://github.com/Moissanite-Labs/gemma):

```bash
hf download ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs --local-dir ./Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs
cd ./Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs

# 1. Verify full SHA-256 manifest across the 1.95 GiB .slgb archive, tokenizer, config, & V2 receipt
sha256sum -c SHA256SUMS

# 2. Clone the standalone bare-metal C++20 / sm_86 CUDA engine (47 kernels, <= 48 regs, 0 spill/LDL/STL)
git clone https://github.com/Moissanite-Labs/gemma.git
```

<details>
<summary>Standalone Stdlib Receipt &amp; .slgb Binary Header Verification (&lt; 10 MiB RAM)</summary>

```python
import hashlib, json, pathlib, struct, zlib

root = pathlib.Path(".")
receipt = json.loads(next(root.glob("*_verification_receipt.json")).read_text(encoding="utf-8"))
for rel, expected in receipt["file_sha256"].items():
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    assert actual == expected, f"digest mismatch for {rel}: {actual} != {expected}"

with (root / "gemma4_formb_g32.slgb").open("rb") as fh:
    raw_hdr = fh.read(64)
hdr = struct.unpack("<7I6H2fQ2I", raw_hdr)
crc_calc = zlib.crc32(raw_hdr[:60] + b"\x00\x00\x00\x00") & 0xFFFFFFFF

assert hdr[0] == 0x534C4734 and hdr[1] == 1, f"bad SLGB magic/version: {hdr[:2]}"
assert hdr[2] == 2, f"unexpected bos_token_id: {hdr[2]} != 2"
assert crc_calc == hdr[-1], f"header CRC mismatch: {hex(crc_calc)} != {hex(hdr[-1])}"
print(f"GEMMA_V2_OK files={len(receipt['file_sha256'])} bos={hdr[2]} linears={hdr[11]} dead_kv_omitted={hdr[12]} crc32={hex(hdr[-1])}")
```

</details>

<details>
<summary>Tokenization Grounding (`bos_token_id = 2`) &amp; Per-Layer Embeddings (`PLE`) Streaming</summary>

* Always prepend `bos_token_id = 2` explicitly across all batch sequences; omitting `bos=2` collapses WikiText-2 first-chunk NLL (`11.2901 -> 4.6075` nats). The runtime engine and tokenizer contract fail closed on inputs missing leading `bos_token_id = 2` on any batch row.
* `gemma4_formb_g32.slgb` omits the untouched `4,697,620,480 B` (`4.375 GiB`) `BF16` `embed_tokens_per_layer.weight` table to avoid duplicating `google/gemma-4-E2B-it`. Pass `--ple-tok-bin <pre_sliced_ple.bin>` when evaluating full-context logits with external PLE slices (`17,920 B/tok`).

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to design, quantize, compile, verify, and execute this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Moissanite Gemma Engine** | **Moissanite Gemma** | Bare-metal `47`-kernel `sm_86` V2 engine, `.slgb` packer/verifier, & tests | [`Moissanite-Labs/gemma`](https://github.com/Moissanite-Labs/gemma) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` & `Hamming(72, 64)` SECDED `A_16` + `Block-H4` quantization & lattice toolkit | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` CUDA/PTX & Intel `AVX-512` VBMI/VNNI inference kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` & `AVX-512` kernels | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology & hardware fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Bit-Identical `.slgb` Reuse (`repack_triggered = false`)** – `Moissanite Gemma V2` keeps `gemma4_formb_g32.slgb` (`111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929`) untouched (`0.0 s` repack, `U-4` loop slot zero-initialized to `K=1` identity, live calibrated `U-4` + `LoopCD` weights persisted cleanly at runtime). Although `Sloane Had.16.3` reduced `WT2` perplexity by `-30.53%` (`397.41 -> 276.06`) and `GSM8K` NLL by `-0.1015` nats in the `277`-tensor `g=32` INT4 ablation, it scored `+0.0028` nats higher on `Countdown` (`1.0645` vs. `1.0616`), so the pre-registered repack gate preserved the existing `Block-H4` binary.
* **Pillar Evaluation Regimes** – Runtime throughput (`B=1 K=1/2/3`, live `B=1 Adaptive`, `B=16 K=1/2`), live `100 Hz` NVML power/energy across all 7 arms, `128K` arena VRAM (`2,154.83 MiB` exact / `2,158.80 MiB` full ECC72 layout / `2,334.94 MiB` `cudaMemGetInfo` @ `pos=131071`), live `check_iris=true` (`27/27`) `Hamming(72, 64)` `SECDED`/`IRIS` safety, and `FP32` logit parity (`3.042e-4` `6/6` at `B=1 K=1`; `3.128e-4` `6/6` at `K=2 LoopCD`; `4.873e-4` `6/6` at `K=3 DGS`; `3.196e-4` `48/48` at `B=16`) were executed directly on the bare-metal CUDA Graph engine. Held-out `LoopCD-Hidden` / `Adaptive K` / `K=3` Double-GS QR uniform token-weighted NLL sweeps and the `Sloane Had.16.3` `277`-tensor ablation were evaluated on `google/gemma-4-E2B-it` (`BF16` base and simulated `g=32` INT4 activations, respectively).
* **SECDED Protection Plane & Text-Only Scope** – Full 64-bit `Hamming(72, 64)` SECDED (`secded72_check32_heal_dev`) protects runtime codewords/scales with non-fatal 1-bit `SEC` healing and fatal 2-bit `DED` rollback alongside `[16, 11, 4]` `0x11111111` LSB parity, while full-file integrity of the archive is enforced via `SHA256SUMS`. Vision and audio towers from `google/gemma-4-E2B-it` are omitted from `.slgb` (text decoder only).
* **Hardware & Telemetry Provenance** – All GPU timings and NVML readings carry `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED` (`NVIDIA GeForce RTX 3080 Laptop GPU`, `80 W` class; laptop thermal and dynamic power limits are uncontrolled).
* **License Inheritance** – Inherited **Apache License 2.0** from [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it) (`https://ai.google.dev/gemma/docs/gemma_4_license`; full text in [`LICENSE`](LICENSE), attribution in [`NOTICE_UPSTREAM_LICENSE.txt`](NOTICE_UPSTREAM_LICENSE.txt)).

## **Citation**

```bibtex
@misc{moissanitelabs2026gemma2,
  title={Moissanite Gemma V2: Zero-Spill Ampere Kernel Fusion, Outlier-Guarded LoopCD-Hidden, and Double-GS Riccati Inference for Gemma-4-E2B},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs}}
}
```
