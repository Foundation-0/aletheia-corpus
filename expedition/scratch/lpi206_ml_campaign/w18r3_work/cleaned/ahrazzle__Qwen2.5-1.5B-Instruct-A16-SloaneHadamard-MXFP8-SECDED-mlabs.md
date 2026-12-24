---
library_name: custom-cuda
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - Qwen/Qwen2.5-1.5B-Instruct
language:
  - en
tags:
  - qwen
  - moissanite-labs
  - aletheia
  - lattice-quantization
  - a16-lattice
  - extended-hamming
  - sloane-hadamard
  - mxfp8
  - secded
  - cuda-sm86
  - zero-spill
  - qwen2
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Moissanite Quant Flagships</a> |
  <a href="https://github.com/Moissanite-Labs/qwen">GitHub</a> |
  <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs

## In plain words

Moissanite Qwen 2.0 is a compressed, bare-metal inference release of Qwen2.5-1.5B-Instruct, a 1.5 billion parameter chat language model, repackaged so it runs at about 4.5 bits per weight on an NVIDIA Ampere GPU. It is the second generation of the Moissanite Qwen line and replaces Moissanite Qwen 1.0's rotation scheme with the Sloane `Had.16.3` Hadamard basis plus activation-Gram error feedback, while the two edge layers get a higher-precision 8.25 bit format. It is for researchers evaluating quantization quality and bare-metal `sm_86` execution, not a general-purpose hosted assistant, and it runs on a custom C++20/CUDA engine rather than standard `transformers`. Running it needs an NVIDIA `sm_86` GPU (the numbers here come from an RTX 3080 Laptop with 8 GiB), the `912,714,688 B` `.slqw` archive and the `49`-kernel engine from Moissanite-Labs/qwen. The honest trade-off: at the same `4.500` bits per weight it gains `+4.893 dB` of output signal-to-quantization-noise ratio over the previous rotation and erases `96.1%` of the GSM8K loss caused by quantization, but it is still slightly behind dense `BF16` (`GSM8K` NLL `1.3276` vs `1.3222`, `WikiText-2` `2.8495` vs `2.8024`).

| Quick read | Result |
| :--- | :--- |
| Base model | `Qwen/Qwen2.5-1.5B-Instruct` (`28` layers, `151,936` vocab, tied embeddings) |
| Weights on disk | `912,714,688 B` (`870.43 MiB`, `4.7304 bpw` file) |
| Hardware | NVIDIA `sm_86` GPU (measured on an RTX 3080 Laptop, 8 GiB) |
| Memory | `4,584.44 MiB` static arena for `B=1 @ 128K` or `B=16 @ 8K` |
| Speed | `203.89 tok/s` at `B=1` (`2.55x` over Moissanite Qwen 1.0); `1,430.17 tok/s` at `B=16` |
| Quality vs dense `BF16` | `GSM8K` NLL `1.3276` vs `1.3222`; `WT2` `2.8495` vs `2.8024` |
| Quantization | `4.500 bpw` `U-1` on `L1..L26` and `lm_head`; `8.25 bpw` `MXFP8` on `L0`/`L27` |
| Integrity | Inline `Hamming(72, 64)` SECDED with DED rollback, plus `IRIS` digests |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **`U-1` (`Sloane Had.16.3` plus activation-Gram error feedback).** Each 16-weight block is rotated into a balanced basis and rounded, then the rounding error is fed into the next block weighted by how strongly each input channel actually fires. It is like a clerk who carries the cents lost on each line into the next line instead of dropping them.
- **Sloane `Had.16.3` rotation.** A 16 by 16 Hadamard matrix with exact rational entries replaces the older `Block-H4` basis and its runtime index shuffles, so the rotation is one clean fixed transform.
- **`MXFP8` on the edge layers `L0`/`L27`.** The first and last layers hold the most extreme values, so they are stored at `8.25` bits in an 8-bit floating format instead of `4.5`, which protects the outlier cliff at a small size cost.
- **Inline `Hamming(72, 64)` SECDED with `(B, t)` DED rollback.** Every 64-bit weight word carries check bits. A single-bit error is healed; a double-bit error throws away the step and restores the saved KV cache snapshot instead of returning wrong tokens.
- **`IRIS` integrity digests.** A `Murmur3-fmix32` hash covers all `255,950,400` weight words, plus a per-step hash of `251,456` words, each compared against a pinned value.
- **`49`-kernel zero-spill CUDA Graph engine.** Every kernel is capped at `48` registers with no stack and no spill, which keeps the whole decode step cheap to launch and fast to run.

Code and technical detail: [qwen](https://github.com/Moissanite-Labs/qwen) for the `U-1` quantizer, `.slqw` verifier and `sm_86` CUDA Graph runtime.


**Moissanite Qwen 2.0** is the second-generation bare-metal **C++20 / CUDA `sm_86`** flagship release of [`Qwen/Qwen2.5-1.5B-Instruct`](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct) (`28` layers, `151,936` vocab, tied embeddings), upgrading [`Moissanite Qwen 1.0`](https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs) with **Sloane `Had.16.3` + Zero-Permutation Activation-Gram Error Feedback (`U-1`)**, boundary **`L0`/`L27` `MXFP8`** outlier cliff protection (`8.25 bpw`), and a **`49`-kernel zero-spill Ampere CUDA Graph engine** (`<= 48` registers, `0 B` stack, `0 B` spill, `0` SASS `LDL`/`STL` verified on the standalone binary, object file, and shared library). Packed into the standalone `912,714,688 B` (`870.43 MiB`, `4.7304 bpw` file / `4.7274 bpw` linear payload / `4.500 bpw` `U-1` layers) **`*.slqw`** archive with inline 64-bit **`Hamming(72, 64)` SECDED**, arbitrary-`(B, t)` DED rollback, and 100%-coverage **`Murmur3-fmix32` `IRIS`** integrity verification, Moissanite Qwen 2.0 raises matched `4.500 bpw` mean Output SQNR by **`+4.893 dB`** (`44.055 dB`, `28/28` layers positive, `p = 0.00025`), erases **`96.1%`** of `GSM8K` quantization NLL degradation (`1.4623 -> 1.3276` vs. `1.3222` dense `BF16`), and drives bare-metal decode to **`203.89 tok/s`** (`B=1`, `2.55x` vs. `Moissanite Qwen 1.0` `79.84 tok/s`, `0.3550 J/tok` @ `71.46 W`) and **`1,430.17 tok/s`** (`B=16`, `0.0563 J/tok` / `17.775 tok/J` @ `79.93 W`).

This release introduces four **key mathematical, numerical, and systems advances**:

* **Sloane `Had.16.3` + Zero-Permutation `ActGram-EF` (`U-1`) + `L0`/`L27` `MXFP8` (`+4.893 dB` SQNR, `96.1%` GSM8K Loss Erased)** – Replaces `Block-H4` and runtime index permutations with the optimal $16 \times 16$ Sloane `Had.16.3` Hadamard basis (`rot_mode = 1`, exact pure-$\mathbb{Q}$ orthogonality) paired with token-proportional `(0.9297, 0.0703)` activation-Gram Cholesky error feedback (`U-1`, `4.500 bpw`, `g=32` on `L1..L26` and tied `lm_head_g32`) and boundary `8.25 bpw` `MXFP8` (`E4M3FN` + `UE8M0`) on outlier-cliff layers `L0` and `L27`. Across all `28/28` layers at matched `4.500 bpw`, `U-1` lifts mean Output SQNR from `39.163 dB` (`Block-H4`) / `39.277 dB` (`Had.16.3`) to **`44.055 dB`** (`+4.893 dB` / `+4.778 dB`, `28/28` positive, `p = 0.00025`).
* **`203.89 tok/s` (`B=1`) & `1,430.17 tok/s` (`B=16`) Zero-Spill `49`-Kernel `sm_86` CUDA Graph Engine** – Fuses exact `int32_t` 3-limb radix-128 **`dp4a22`** GEMVs (`B=1`) and `FP16`-split `mma.sync.aligned.m16n8k16` Tensor Core GEMMs (`B=16`) with `14`-bit `4.500 bpw` `U-1` nibble decoding and `MXFP8` dequantization across `49/49` kernels strictly capped at `<= 48` registers (`0 B` stack, `0 B` local, `0 B` spill, `0` `LDL`/`STL` across bench, `.o`, and `.so`; `compute-sanitizer --tool memcheck` `0` errors), reaching **`203.89 tok/s`** at `B=1, t=128` (`4.905 ms/tok`, `t=1024`: **`187.01 tok/s`**) and **`1,430.17 tok/s`** at `B=16, t=128` (`11.187 ms`).
* **Static `128K` / `B=16 @ 8K` Arena (`4.58 GiB`), `0 B` Dynamic Alloc, & Exact `.slqw` Parity** – Allocates all weights, `28`-layer `BF16` KV cache, scratchpad, and `64 B` fault canary in a single pre-sized arena (`4,584.44 MiB` layout / `4,986.06 MiB` live `cudaMemGetInfo` <= `5,939.20 MiB` budget for `B=1 @ 128K` and `B=16 @ 8K`, `pos=32767` and `pos=131071` verified; `B=16 @ 128K` `58,344.44 MiB` cleanly rejected fail-closed; `0 B` dynamic VRAM growth over `1,000` decode steps). Direct `16 x 64` (`1,008`-token) held-out CUDA `--eval-nll` matches PyTorch `.slqw` (`3.0808` vs. `3.0852`, `|dNLL| = 0.0044`, `64`-token `B=1` `cos = 0.999972`, `B=16` `cos = 0.999971`, vs. dense `BF16` `cos = 0.994237`).
* **Inline `Hamming(72, 64)` SECDED + Arbitrary-`(B, t)` DED Rollback + 100%-Coverage `Murmur3-fmix32` `IRIS`** – Protects every `U-1` 64-bit nibble pair and `MXFP8` weight + `UE8M0` scale word with inline `Hamming(72, 64)` SECDED (`3/3` `B=1`, `4/4` `B=16`, `1/1` ECC-bit, `1/1` MXFP8 data, and `1/1` MXFP8 scale single-bit heals; `3/3` selftest DED traps; `1/1` `B=1 @ t=100` and `1/1` `B=16 @ t=5` live DED zero-logit + KV rollback traps; `0` clean live SEC/DED trips), backed by 100%-coverage `255,950,400`-word device `IRIS` (`0x33c6ffad`), per-step `251,456`-word `IRIS` (`0xd38baf39`), IEEE CRC-32 header (`0x8df72e44`) and payload (`0x6ebcb007`), and `BOS=151643` / `[0, T_cap)` bounds guards.

## **Models Overview**

Weights in interior layers `L1..L26` and the tied output head (`lm_head_g32`, `183` linear operators, `45,312,000` groups at `g=32`) are rotated in `16`-element blocks by the exact orthogonal Sloane `Had.16.3` transform (`0.25 * H_{16,3}`) and quantized with activation-Gram Cholesky error feedback (`U-1`) into `4`-bit two's-complement nibbles (`16 B` weights + `2 B` `FP16` scale = `4.500 bpw` wire payload), then guarded at runtime by `Hamming(72, 64)` parity bytes. Edge layers `L0` and `L27` (`14` linear operators, `2,924,544` groups at `g=32`) use `8.25 bpw` `MXFP8` (`E4M3FN` weights + `UE8M0` scales) with `Hamming(72, 64)` coverage over both data words and `UE8M0` scales. All `144,896` `FP32` normalization weights, QKV biases, and `64` `inv_freq` RoPE entries are stored losslessly inside the `912,714,688 B` `.slqw v2` binary (`3.38x` smaller than the `3,087,467,144 B` dense `BF16` checkpoint).

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`Qwen/Qwen2.5-1.5B-Instruct`](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct) (`28` layers, `hidden = 1536`, `interm = 8960`, `12Q / 2KV` heads, `head_dim = 128`, `vocab = 151,936`, tied embeddings, `bos = 151643`) |
| **Format & Engine** | Bare-metal `.slqw v2` archive (`*.slqw`) + `49`-kernel zero-spill `sm_86` C++20/CUDA engine ([`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen)) |
| **Quantized Linear Coverage** | `183` `U-1` (`Sloane Had.16.3 + ActGram-EF`, `4.500 bpw`, `45,312,000` `g=32` groups) + `14` `MXFP8` (`L0`/`L27`, `8.25 bpw`, `2,924,544` `g=32` groups) = **`197` linears** (`4.7274 bpw` linear / `4.7304 bpw` file) |
| **Error-Correcting Code & Integrity** | Inline `Hamming(72, 64)` SECDED (`U-1` 64-bit nibble words + `MXFP8` data & `UE8M0` scales) + device `Murmur3-fmix32` `IRIS` (`full = 0x33c6ffad` / `255,950,400` words, `step = 0xd38baf39` / `251,456` words) |
| **Archive Footprint & Digests** | **`912,714,688 B`** (`870.43 MiB` / `0.913 GB`, header CRC-32 `0x8df72e44`, payload CRC-32 `0x6ebcb007`) |
| **Static Arena Memory Envelope** | `4,584.44 MiB` (`4.48 GiB`, `4,986.06 MiB` live `cudaMemGetInfo`) for **`B=1 @ 128K`** and **`B=16 @ 8K`** (`<= 5,939.20 MiB`; `0 B` dynamic decode alloc over `1,000` steps) |
| **Verified `.slqw` SHA-256** | `b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564` |

## **Benchmark Results & Pareto Evaluations**

### **1. Quality: Matched `4.500 bpw` Layer Output SQNR & Held-Out NLL vs. Dense `BF16` & `Moissanite Qwen 1.0`**

Calibration (`WT2 validation` `48 x 256`, `GSM8K train` `64`, `Countdown seed 194001` `64`) and held-out evaluation (`WT2 test` `48 x 256` / `12,240` target tokens, `GSM8K test` `64` / `11,574` target tokens, `Countdown seed 194002` `64` / `1,794` target tokens) are strictly disjoint with explicit `BOS = 151643` and uniform token-weighted NLL denominators (scoring PyTorch float/BF16 attention over the exact quantized `.slqw` weights). Token-proportional ActGram calibration uses weights `(0.9297, 0.0703)` with `ef_clamp_sat_rate = 1.15e-5`.

| Configuration / Arm | `4.5 bpw` Mean SQNR (`28L`) | `WT2 test` NLL (`PPL`) | `GSM8K test` NLL (`PPL`) | `Countdown test` NLL (`PPL`) | Notes |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Dense `BF16` (`Qwen2.5-1.5B-Instruct`) | `—` | `2.8024` (`16.4841`) | `1.3222` (`3.7516`) | `2.5467` (`12.7644`) | `3,087,467,144 B` (`16.00 bpw`) |
| `Arm A`: `Block-H4` (`Moissanite Qwen 1.0`-style `4.5 bpw`) | `39.163 dB` | `2.9899` (`19.8844`) | `1.4623` (`4.3159`) | `2.7924` (`16.3201`) | Matched `4.500 bpw` `g=32` anchor |
| `Arm B`: `Sloane Had.16.3` (`4.5 bpw`) | `39.277 dB` | `2.9988` (`20.0606`) | `1.4441` (`4.2382`) | `2.5709` (`13.0777`) | Pure-`Q` verified `Had.16.3` |
| `Arm C`: `U-1` (`Had.16.3 + ActGram-EF`, `4.5 bpw`) | **`44.055 dB`** | `2.8532` (`17.3424`) | `1.3287` (`3.7759`) | `2.5191` (`12.4175`) | **`+4.893 dB` vs A** (`28/28`, `p = 0.00025`); **`+4.778 dB` vs B** (`p = 0.00025`) |
| **`Moissanite Qwen 2.0` (`U-1 + L0/L27 MXFP8`, This Release)** | **`44.055 dB`** (`L1..26`) | **`2.8495`** (`17.2798`) | **`1.3276`** (`3.7719`) | **`2.5043`** (`12.2351`) | **`96.1%` GSM8K quant loss erased**; `912,714,688 B` (`4.73 bpw`) |

* **Live `1,008`-Token CUDA `--eval-nll` & Prompt Parity (`RTX 3080 Laptop sm_86`):** Direct `16 x 64` held-out binary CUDA NLL = **`3.0808`** vs. PyTorch `.slqw` NLL = **`3.0852`** (`|dNLL| = 0.0044 <= 0.05`, last-logit min `cos = 0.999426`). On `64`-token prompts, `B=1` CUDA vs. `.slqw` Python achieves **`cos = 0.999972`** (`max_abs = 0.1429`), `B=16` achieves **`cos = 0.999971`**, and CUDA vs. Dense `BF16` achieves **`cos = 0.994237`**.

### **2. Bare-Metal `sm_86` CUDA Graph Throughput, Memory Safety, & Fault Injection**

All CUDA Graph timings and fault-injection tests ran live on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` (`357.14 GB/s` bidirectional / `178.57 GB/s` D2D copy ceiling, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

| Release / Workload | Context (`t`) | Throughput (`tok/s`) | Step Latency (`ms`) | Arena Footprint (`<= 5,939.20 MiB`) | Fault / Parity Verification |
| :--- | :---: | :---: | :---: | :---: | :--- |
| [`Moissanite Qwen 1.0`](https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs) (`B=1`, PyTorch `StaticCache` Graph) | `384` | `79.84` | `12.525` | `4,662.1 MiB` peak alloc (`1.36 GB` weights) | `0` SECDED, `0.97827 J/tok` @ `78.00 W` |
| **`Moissanite Qwen 2.0` (`B=1`, Bare-Metal `sm_86` Graph)** | **`128`** | **`203.89`** (**`2.55x`**) | **`4.905`** | **`4,584.44 MiB`** (`4,986.06 MiB` live @ `128K`) | `cos = 0.999972`, `3/3` SEC, `1/1` DED rollback (`t=100`), `1/1` IRIS traps |
| **`Moissanite Qwen 2.0` (`B=1`, Bare-Metal `sm_86` Graph)** | **`1024`** | **`187.01`** | **`5.347`** | `0 B` dynamic alloc (`1,000` steps) | `pos=32767` & `pos=131071` finite logits verified |
| **`Moissanite Qwen 2.0` (`B=16`, Bare-Metal `sm_86` Graph)** | **`128`** | **`1,430.17`** | **`11.187`** | **`4,584.44 MiB`** @ `B=16, 8K` (`B=16, 128K` rejected) | `cos = 0.999971`, `4/4` SEC, `1/1` DED rollback (`t=5`), `1,008`-tok NLL parity |

*(Compiler & Fault Telemetry: `49/49` kernels across standalone bench, `.o`, and `.so` compile at `<= 48` registers with `0 B` stack, `0 B` local, `0 B` spill, and `0` SASS `LDL`/`STL`; `compute-sanitizer --tool memcheck` `0` errors; `b1_sec = 3/3`, `b16_sec = 4/4`, `ecc_sec = 1/1`, `mxfp8 = (data: 1/1, scale: 1/1)`, `selftest_ded = 3/3`, `loaded_ded_rollback = (B1: 1/1, B16: 1/1)`, `iris_step_trap = 1/1`, `iris_full_trap = 1/1`, `bos_multi_row_trap = 1/1`, `pos_oob_trap = 1/1`, live `sec = 0`, `ded = 0`, `iris_poisoned = 0`, `iris_mismatch = 0`, `bos_violations = 0`.)*

### **Energy Efficiency & Power Profile**

Measured live on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` via `100 Hz` (`10 ms` steady-clock `sleep_until`) `libnvidia-ml.so.1` sampling with trapezoidal energy integration over continuous CUDA Graph decode windows (`provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`):

| Hardware Target | Workload / Regime | NVML Window (`tok/s`) | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Samples (`Rate`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `RTX 3080 Laptop (sm_86)` | `Moissanite Qwen 1.0` `B=1` CUDA Graph (`384` tok) | `79.84` | `78.00` (`78.002`) | `0.97827` | `1.022` (`1.0222`) | `0.10435` | `68 °C` | `100 Hz` |
| `RTX 3080 Laptop (sm_86)` | **`Moissanite Qwen 2.0` `B=1` (`t=128`, `rot=1`)** | `201.29` (`203.89` med) | **`71.46`** (`71.458`) | **`0.3550`** (`0.354999`, **`2.76x` lower**) | **`2.817`** (`2.81691`) | `0.030175` | `66 °C` | `152` (`100.0 Hz`) |
| `RTX 3080 Laptop (sm_86)` | **`Moissanite Qwen 2.0` `B=16` (`t=128`, `rot=1`)** | `1,420.85` (`1,430.17` med) | **`79.93`** (`79.934`) | **`0.0563`** (`0.056258`) | **`17.775`** (`17.77524`) | `0.033755` | `68 °C` | `152` (`100.0 Hz`) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Standard NVML telemetry schema fields logged in [`verification_receipt.json`](verification_receipt.json): `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_temp_c`, `nvml_hz`, `nvml_samples`.)*

## **Getting Started**

Download the verified `.slqw v2` binary (`912,714,688 B`), tokenizer files, verification receipt, and `SHA256SUMS`, verify everything offline on CPU with zero dependencies, and pair with the bare-metal `sm_86` engine repository at [`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen):

```bash
hf download ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs --local-dir ./Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs
cd ./Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs

# 1. Verify full SHA-256 manifest across weights, tokenizer, config, receipt, and CLI
sha256sum -c SHA256SUMS

# 2. Run pure-stdlib fail-closed pre-load verification (< 1 s, checks header/payload CRC-32, 197 monotonic descriptors, 28 layers, & IRIS digests)
python3 -I -B *_inference.py --model-dir . --verify

# 3. Build and run the bare-metal sm_86 CUDA Graph engine from Moissanite-Labs/qwen
git clone https://github.com/Moissanite-Labs/qwen.git
```

<details>
<summary>Standalone Stdlib Header &amp; Receipt Check (&lt; 10 MiB RAM)</summary>

```python
import hashlib, json, pathlib, struct, zlib

root = pathlib.Path(".")
receipt = json.loads((root / "verification_receipt.json").read_text(encoding="utf-8"))
for rel, expected in receipt["file_sha256"].items():
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    if actual != expected:
        raise RuntimeError(f"digest mismatch for {rel}: {actual} != {expected}")

with next(root.glob("*.slqw")).open("rb") as fh:
    hdr_bytes = fh.read(128)
hdr = struct.unpack("<12I4Q2f10I", hdr_bytes)
hcrc = zlib.crc32(hdr_bytes[104:128], zlib.crc32(hdr_bytes[:100], 0)) & 0xFFFFFFFF

if hdr[0] != 0x534C5157 or hdr[1] != 2 or hcrc != hdr[21]:
    raise RuntimeError("Invalid .slqw v2 header or CRC-32")
print(f"qwen_V2_OK files={len(receipt['file_sha256'])} rot_mode={hdr[10]} hcrc={hex(hcrc)} step_iris={hex(hdr[18])} full_iris={hex(hdr[19])}")
```

</details>

<details>
<summary>.slqw v2 Wire Format &amp; Zero-Spill Build Commands</summary>

* **Binary Layout (`912,714,688 B`):** `128 B` `SlqwRuntimeHeader` (`magic = 0x534C5157`, `version = 2`, `rot_mode = 1`, `flags = 1`) -> `197 x 32 B` `SlqwRuntimeLinearDesc` (`45,312,000` `U-1` `g=32` groups + `2,924,544` `MXFP8` `g=32` groups, monotonic disjoint offsets) -> `28 x 88 B` `SlqwRuntimeLayerDesc` -> `64 x 4 B` `inv_freq` (`theta = 1e6`) -> `144,896 x 4 B` `FP32` norms/biases -> `U-1` packed nibbles (`16 B/grp`) & `FP16` scales (`2 B/grp`) -> `MXFP8` `E4M3FN` weights (`32 B/grp`) & `UE8M0` scales (`1 B/grp`).
* **Local Build & SASS Verification (`Moissanite-Labs/qwen`):** `make test-cpu && make audit-sass && make clean` verifies `g++ -std=c++20 --cpu-selftest` and `nvcc -arch=sm_86` `49/49` kernels (`<= 48` registers, `0 B` stack, `0 B` spill, `0` `LDL`/`STL` across bench, `.o`, and `.so`).

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to design, quantize, compile, verify, and execute this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Inference Engine & Quantizer** | **Moissanite Qwen** | `U-1` (`Sloane Had.16.3 + ActGram-EF`), `.slqw v2` pre-load verifier, & `49`-kernel `sm_86` CUDA Graph runtime | [`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Sloane Had.16.3` / `MXFP8` quantization toolkit | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` `dp4a22` / `mma.m16n8k16` & `AVX-512` VBMI/VNNI kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` invariants for zero-spill `sm_86` & `AVX-512` kernels | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology & hardware fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated 3-mode `-I` parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Static Weight-Payload `IRIS` + `CRC-32` vs. Dynamic `KV` Cache Scope** – Static `Murmur3-fmix32` `IRIS` (`full = 0x33c6ffad`, `step = 0xd38baf39`) and full-file IEEE `CRC-32` (`0x6ebcb007`) cover `100%` of immutable `.slqw` weight arrays, `U-1` `fp16` scales, `MXFP8` scales, `FP32` norms/biases, and `inv_freq` RoPE constants. Inline `Hamming(72, 64)` SECDED operates in registers on `U-1` 64-bit nibble words and `MXFP8` data + `UE8M0` scales (non-scrubbing). Mutable runtime `BF16` KV cache (`d_p5`) is **not** covered by static `.slqw` `IRIS` or `CRC-32`; instead it is protected by strict `0 <= pos < T_cap` bounds checks and arbitrary-`(B, t)` `kv_slot_snap_or_restore_sm86` rollback on DED fault detection.
* **Evaluation Scope** – Held-out `WT2`, `GSM8K`, and `Countdown` NLL comparisons score PyTorch float/BF16 attention over the exact dequantized `.slqw` weights (`W_emb`/`lm_head` + `L0..L27`), supplemented by direct end-to-end `16 x 64` (`1,008`-token) CUDA `--eval-nll` parity (`3.0808` CUDA vs. `3.0852` PyTorch `.slqw`, `|dNLL| = 0.0044`, `last_cos = 0.999426`) and `64`-token logit cosine parity (`0.999972` `B=1`, `0.999971` `B=16`).
* **Arena Batch Envelope** – Static pre-allocation fits `B=1 @ 128K` and `B=16 @ 8K` inside `4,584.44 MiB` (`4,986.06 MiB` live `cudaMemGetInfo <= 5,939.20 MiB`), while `B=16 @ 128K` (`58,344.44 MiB`) exceeds `8 GiB` VRAM and is rejected fail-closed at load time.
* **Hardware & Telemetry Provenance** – All CUDA timings and NVML readings were measured on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` and carry `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
* **License Inheritance** – Inherited **Apache License 2.0** from [`Qwen/Qwen2.5-1.5B-Instruct`](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct) (`https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/blob/main/LICENSE`; full text in [`LICENSE`](LICENSE), attribution in [`NOTICE_UPSTREAM_LICENSE.txt`](NOTICE_UPSTREAM_LICENSE.txt)).

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen2,
  title={Moissanite Qwen 2.0: Sloane Had.16.3, Zero-Permutation ActGram Error Feedback, and Zero-Spill Ampere Inference for Qwen2.5-1.5B-Instruct},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs}}
}
```
