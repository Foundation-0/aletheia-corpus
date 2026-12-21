---
library_name: custom-cuda
license: apache-2.0
license_link: https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - thinkingmachines/Inkling-2-Mini
language:
  - en
tags:
  - inkling
  - inkling
  - moissanite-labs
  - aletheia
  - lattice-quantization
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - kv-quantization
  - hadamard-rotation
  - cuda-sm86
  - avx512
  - zero-spill
  - recurrent-loop
  - moe
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Best in Class (Custom Stack)</a> |
  <a href="https://github.com/Moissanite-Labs/qing">GitHub</a> |
  <a href="https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs

## In plain words

Moissanite Inkling 2.0 is a bare-metal inference release for Inkling-2-Mini, a large mixture-of-experts language model with 26.39 billion parameters in total and 5.35 billion active per token at its default loop depth `K=3`, and its job is to shrink the attention cache so long contexts fit on one laptop GPU. It reuses the exact `11.239 GiB` weight archive from Moissanite Inkling 1.0 with no repacking, and adds a rotated, quantized key and value cache (`KV`) built from an `H_8 x Had.16.3` transform, so cached attention states take `3.0625` bits per value (`5.2245x` smaller than `BF16`) or `2.5625` bits (`6.2439x`). It is aimed at researchers and engineers testing quantized `KV` caches, long-context retrieval and hybrid CUDA plus `AVX-512` execution, not at general production serving, and it needs the companion `qing` engine. The hardware used here is an NVIDIA RTX 3080 Laptop GPU with 8 GiB plus an Intel Core i9-11900H, and a `32,768` token context runs in `6.122 GiB` of static VRAM with `0 B` of dynamic allocation during decode. The honest trade-off is mixed: retrieval is perfect (`100.00%`, `40/40` Passkey Needle) and `WikiText-2` loses only `+0.0124` nats, but `GSM8K` loses `+0.0258` nats with the quantized cache (`0.0058` above the `+0.02` target) and `K=3` throughput is `36.47 tok/s` at `B=1`, below `39.34 tok/s` for `FP32` `KV`, with `134.07 tok/s` at `B=16` under the `155 tok/s` laptop target.

| Quick read | Result |
| :--- | :--- |
| Base model | `thinkingmachines/Inkling-2-Mini` (`26.39B` total, `5.35B` active at `K=3`) |
| Weights on disk | `12,067,738,528 B` (`11.239 GiB`) `.slqi` archive, zero repack |
| Hardware | RTX 3080 Laptop (8 GiB) + Intel Core i9-11900H |
| Memory | `6.122 GiB` static VRAM at `T = 32,768` |
| KV cache | `3bK/3bV` `3.0625 bpw` (`5.2245x` vs `BF16`) or `3bK/2bV` `2.5625 bpw` (`6.2439x`) |
| Long-context retrieval | `100.00%` (`40/40`) Passkey Needle at `L = 1024/2048` |
| Quality vs `FP32` KV | `WikiText-2` `+0.0124` nats; `GSM8K` `+0.0258`; `Countdown` `+0.0009` |
| Speed | `36.47 tok/s` (`B=1`, `K=3`); `134.07 tok/s` (`B=16`, `K=3`) |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Rotated, quantized `KV` ring.** Before compressing the cache, every 128-dimensional key and value vector is rotated by an exactly invertible orthogonal transform so its entries bunch into a predictable range, then rounded to a few calibrated levels. It is like sorting a messy drawer before packing it, so the packing loses less.
- **Lloyd-Max levels calibrated on held-out validation only.** The 8 or 4 levels are not evenly spaced; they sit where the data actually clusters, like placing shelves where people reach most. Calibration used `WikiText-2` validation and nothing from the evaluation sets.
- **Split-`KV` parity cure.** The output projection `W_o` is computed as three `BF16` pieces (high, middle, low) summed in `FP32`, and partial attention results from different tiles are merged in `FP64`. Together these cut the `B=2` error `29.9x` (`1.055e-3` to `3.529e-05`).
- **Hardened `AVX2`/`AVX-512` cold-expert engine.** A range guard refuses inputs above `128` rather than letting a saturating instruction wrap silently, and an exact algebraic check (Freivalds test over the prime field `GF(2^61 - 1)`) verifies the matrix product, catching `64/64` injected faults.
- **Zero-spill `sm_86` kernels.** Every CUDA entry point compiles at `<= 48` registers with `0 B` of stack and spill, which keeps the decode loop fast and predictable.

Code and technical detail: [qing](https://github.com/Moissanite-Labs/qing) for the runtime engine, quantized `KV` ring and `.slqi` contract.


**Moissanite Inkling 2.0** is the quantized-KV, split-KV-cured, and `AVX-512`/`AVX2`-hardened bare-metal **CUDA `sm_86` + Intel `AVX-512`** inference release for [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`26.39B` total / `26.07B` text / `5.35B` active at `K=3`, `24` physical layers with a `12`-layer recurrent loop core `L6..17`, `128` routed experts/layer top-`8`, `head_dim = 128`, `use_value_norm_no_gamma = true`, `0` text `k_bias` tensors). Reusing the bit-identical **`11.239 GiB`** (`12.07 GB`, `12,067,738,528 B`, `0.0 s` repack) zero-overflow `.slqi` weight archive from [`ahrazzle/Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs`](https://huggingface.co/ahrazzle/Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs) alongside the exact upstream `config.json`, Moissanite Inkling 2.0 introduces an exact-pass full-`128D` **`H_8 x Had.16.3` rotated quantized KV ring** (`3bK/3bV` `3.0625 bpw` / `5.2245x` vs `BF16` default; `3bK/2bV` `2.5625 bpw` / `6.2439x` vs `BF16` compact), fits **`T = 32,768` (`K=3`)** live inside **`6.122 GiB`** static VRAM (`0 B` dynamic decode allocation across `1,000` steps), achieves **`100.00%` (`40/40`) Passkey Needle** retrieval across `L = 1024/2048` and `5` depths on both quantized KV profiles, cuts **`B=2 (pos=0..259)`** split-KV parity error **`29.9x`** (`1.055e-3 -> 3.529e-05`, `cos_min = 1.0000000`) plus **`B=1 (pos=0..1030, dist>=1024)`** relative-bias parity (**`8.392e-05`**, `cos = 1.0000000`), and hardens the CPU cold-expert pool with `16x16` `AVX2` transpose, fail-closed `u <= 128` `VPMADDUBSW` saturation protection (`rc = -2` on `u = 129`), and `64/64` exact `GF(2^61 - 1)` Freivalds verification.

> [!IMPORTANT]
> **Live Hardware Verification & Honest Boundary Disclosure:** All parity, held-out quality, `T = 32,768` arena fit, safety-trap, compiler/SASS, and `100 Hz` NVML numbers below were measured live on an `NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB, sm_86)` + `Intel Core i9-11900H` against the immutable `12.07 GB` `.slqi` archive with matched `t_max_per_b = 64` across throughput arms. Zero-spill `sm_86` SASS (`40` main / `141` bench / `141` shared kernels `<= 48` regs, `0 B` spill, `0` `LDL`/`STL`), `FP32` parity (`B=1` `1.371e-05`, `B=2 pos=0..259` `3.529e-05`, `B=1 pos=0..1030` `8.392e-05`, `B=16` `2.131e-04` `16/16` top-1), SECDED/IRIS/AVX safety traps (`0/0` clean, `3/3` SEC, `3/3` DED, `1/1` IRIS, `3/3` runtime traps, `64/64` Freivalds), `T = 32,768` static fit (`6.122 GiB`, `pos=32767` executed, `pos=32768` rejected, `0 B` dynamic alloc, `0` Kirchhoff imbalance), `100%` (`40/40`) Passkey Needle, `WT2` (`+0.0124` nats), and `Countdown` (`+0.0009` nats) all clear their targets, while `GSM8K` quantized-KV delta (`+0.0258` nats on `3bK/3bV` vs `FP32` KV, `0.0058` above `+0.02`), `B=1 K=3` quantized-KV throughput (`36.47 tok/s`, `cold_stall = 0.3439` vs `39.34 tok/s` `FP32` KV on matched `t_max_per_b = 64`), and `B=16 K=3` throughput (`134.07 tok/s`, `+11.0%` over same-run `120.74 tok/s` `FP32` KV, below the `155 tok/s` laptop target) are reported transparently below.

This 2.0 release delivers four **key mathematical and systems advances**:

* **Exact-Pass Full-`128D` `H_8 x Had.16.3` Quantized KV Ring (`crest = 1.0`, `sink = 0`, `100%` Passkey)** – Applies the exact orthogonal flat-entry transform $R = \frac{1}{\sqrt{128}}(H_8 \otimes I_{16})\,\mathrm{diag}(s)\,(I_8 \otimes \mathrm{Had.16.3})\,\mathrm{diag}(d)$ ($R^T R = I_{128}$, exact $\mathbb{Q}$-verified $\mathrm{crest}^2 = 1/1$) to every `head_dim = 128` key and value vector with symmetric Lloyd–Max centroids calibrated strictly on `wikitext-2-raw-v1/validation` (`0` eval peeking). At `T = 32,768` (`K=3`, `8` full + `40` sliding pass-layers), `3bK/3bV` (`49/16 = 3.0625 bpw`, `784 B/tok/layer`, `256/49 = 5.2245x` vs `BF16`) packs the entire `32K` KV cache into **`226.62 MiB`** (`237,633,536 B`, saving `957.38 MiB` vs `1,184.00 MiB` `BF16`), and `3bK/2bV` (`41/16 = 2.5625 bpw`, `656 B/tok/layer`, `256/41 = 6.2439x` vs `BF16`, leveraging `use_value_norm_no_gamma = true`) packs `32K` into **`189.62 MiB`** (`198,836,224 B`, saving `994.38 MiB`) and fits `128K` in `681.62 MiB`. Both profiles achieve **`100.00%` (`40/40`) Passkey Needle** retrieval across `L = 1024/2048` and `5` depths while executing `pos = 32,767` live inside **`6.122 GiB`** VRAM.
* **`29.9x` `B=2 (pos=0..259)` Split-KV & `W_o` Parity Cure (`1.055e-3 -> 3.529e-05`)** – Upgrades the `168`-tensor unquantized `BF16` loop-core `W_o` projection (`L6..17`) to a 3-term `BF16` mantissa split (`a_hi + a_mid + a_lo`, full `24`-bit `FP32` precision with `0` extra weight loads) paired with `FP64` online-softmax partition merging across split-KV tiles and exact `dist >= 1024` sliding-window relative-bias zero masking (`pos=0..1030` error **`8.392e-05`**), reducing `B=2 (pos=0..259, b_split_cnt=4)` max logit error vs. `FP32` `Inkling2LoopForCausalLM` from `1.055e-3` to **`3.529e-05`** (`cos_min = 1.0000000`) while maintaining **`1.371e-05`** (`B=1`), **`2.131e-04`** (`B=16 pos=0`, `16/16` top-1), and **`4.864e-05`** (`B=16 pos=0..7`).
* **Hardened C11 `AVX-512` / `AVX2` Cold-Expert Engine (`u <= 128` Guard + `16x16` Transpose + `64/64` Freivalds)** – Integrates `4 x (8x8)` `AVX2` `16x16` `int32` transposition with runtime ISA detection, fail-closed `u <= 128` saturation domain guards (`rc = -2` on `u >= 129`) protecting all non-VNNI `AVX2`/`AVX-512BW` `VPMADDUBSW` split-scale paths (preserving full `[0..255]` `VPDPBUSD` 32-bit exactness on `AVX-512 VNNI`), and exact `GF(2^61 - 1)` Mersenne Freivalds algebraic checking (`64/64` single-entry faults detected, `0` false negatives, `ASan`/`UBSan` clean with `0 B` stderr).
* **Zero-Spill `40`-Main / `141`-Shared `sm_86` Kernels & Fail-Closed Hardware Safety** – Every CUDA entry point (`40` main, `141` bench, `141` shared `.so` kernels) compiles with **`<= 48` registers**, **`0 B` stack**, **`0 B` spill**, and **`0` SASS `LDL`/`STL`** instructions (`nvcc -arch=sm_86 -O3 --Werror all-warnings`), verified live with `0/0` clean SECDED errors, `3/3` SEC heal (`0.0` diff), `3/3` DED safe halt, `1/1` IRIS canary trap, `3/3` live `step()` runtime traps (`gpu_ded`, `gpu_iris`, `avx_cold_ded`), `0`-ULP canonical `128`-lane tree reduction, `126/126` exact `FP8 E4M3FN`, and `123/123` exact `FP8 E5M2`.

## **Models Overview**

Moissanite Inkling 2.0 mounts the immutable `12,067,738,528 B` (`11.239 GiB`) `qing-formb-v1` archive (`inkling2_formb.slqi`, `wire_variant = 1`, `ZERO_TABLE_SOA_3125BPW`) with zero weight repacking (`0.0 s`): every `16`-element weight block is rotated by an order-`4` Walsh–Hadamard transform (`Block-H4`) and quantized onto $A_{16} = 2\mathbb{Z}^{16} + C_{[16, 11, 4]}$. `L0..19` routed experts (`2,560` slots) pack into `3`-plane `g=128` Structure-of-Arrays bitplanes (`3.125 bpw`, `3,110,400 B`/expert), while `L20..23` exit experts (`512` slots), `132` attention linears, and `lm_head` pack into `4.5 bpw` `g=32` nibbles (`4,478,976 B`/exit expert), leaving all `168` loop-core `BF16` tensors in `L6..17` unquantized.

Because `Inkling-2-Mini` uses NoPE + relative position bias with `0` text `k_bias` tensors, orthogonality of $R_K$ and $R_V$ lets the `sm_86` attention kernel rotate queries once ($q_{\mathrm{rot}} = R_K q$) before the token loop and invert $R_V^T$ once in the merge kernel (`inkling2_attn_merge_gate_h8had163_sm86`), reading only `49 B` K (`48 B` `3-bit` + `1 B` `FP8 E4M3FN` scale) and `49 B` (`3-bit`) or `33 B` (`2-bit` + `1 B` `FP8 E5M2` scale) V per token-head inside the inner loop.

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`26.39B` total / `26.07B` text / `5.35B` active @ `K=3`, `24` physical layers, `L6..17` loop `K=3` default, `128` experts top-`8`, `hidden=2304`, `24Q/8KV`, `head_dim=128`, `eos=200006`) |
| **Root Config (`config.json`)** | Exact upstream `thinkingmachines/Inkling-2-Mini` `config.json` (`2,722 B`, SHA-256 `a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc2`), checksum-bound in `SHA256SUMS` & receipt |
| **Weight Archive & Engine** | Bit-identical `qing-formb-v1` (`.slqi` magic `0x534C5149`, `v1`, `wire_variant=1`, header CRC-32 `0x1d7531de`) + `40`-main / `141`-bench / `141`-shared `sm_86` CUDA + `AVX-512`/`AVX2` engine (`<= 48` regs, `0 B` spill, `0` `LDL`/`STL`) |
| **Quantized KV Profiles (`K=3`)** | **Default `3bK/3bV`:** `49/16 = 3.0625 bpw` (`784 B/tok/layer`, `5.2245x` vs `BF16`, `226.62 MiB` @ `32K`) · **Compact `3bK/2bV`:** `41/16 = 2.5625 bpw` (`656 B/tok/layer`, `6.2439x` vs `BF16`, `189.62 MiB` @ `32K`, `681.62 MiB` @ `128K`) |
| **Error-Correcting Code & Safety** | Extended Hamming `[16, 11, 4]` `SECDED` + `IRIS` canary (`0/0` clean, `3/3` SEC `0.0` diff, `3/3` DED safe halt, `1/1` IRIS, `3/3` runtime `step()` traps, `0`-ULP tree reduce) + C11 `u <= 128` guard (`rc = -2`) + `64/64` `GF(2^61-1)` Freivalds |
| **Archive Footprint (`inkling2_formb.slqi`)** | `12,067,738,528 B` (`11.239 GiB` / `12.07 GB`, `0.0 s` zero-repack reuse) |
| **Static Runtime Memory Envelope** | **`6.122 GiB`** (`6,573,457,408 B` `<= 6.20 GiB`) static VRAM at `T = 32,768` (`1,571` hot slots `3bK/3bV`, `1,584` hot slots `3bK/2bV`; `1,614` hot slots in serving benches vs `1,505` `FP32` KV; `0 B` dynamic decode alloc over `1,000` steps) |
| **Verified `.slqi` SHA-256** | `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf` |

## **Benchmark Results & Pareto Evaluations**

All evaluations were run solo on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` + `Intel Core i9-11900H (8C/16T AVX-512 VNNI + VPOPCNTDQ)` with symmetric Lloyd–Max KV centroids calibrated strictly on `wikitext-2-raw-v1/validation` (`32,768` rotated KV vectors, `0` held-out peeking).

### **1. Held-Out Quality & Long-Context Retrieval (`K=3`, Disjoint Calibration)**

| KV Mode Profile | KV Rate (`bpw` / Comp. vs `BF16`) | `WikiText-2` (`T=2048`) NLL / PPL | Delta vs `FP32` KV | Passkey Needle (`N=40`, `L=1024/2048`, `5` Depths) | `GSM8K` (`K=3`) NLL (Delta) | `Countdown` (`K=3`) NLL (Delta) | `ARC-Easy` (`N=64`, `acc_norm`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `FP32` Exact KV (Baseline) | `32.0` (`0.50x`) | `2.0759` / `7.971` | `+0.0000` | `100.00%` (`10/10` @ `1K`) | `1.4427` (`+0.0000`) | `2.2252` (`+0.0000`) | `87.50%` (`56/64`) |
| **`H_8 x Had.16.3` `3bK/3bV` (Default)** | **`3.0625`** (`5.2245x`) | **`2.0883` / `8.071`** | **`+0.0124`** (`<= +0.15`) | **`100.00%` (`40/40`)** | `1.4685` (`+0.0258`) | **`2.2261`** (`+0.0009 <= +0.02`) | `84.38%` (`54/64`) |
| **`H_8 x Had.16.3` `3bK/2bV` (Compact)** | **`2.5625`** (`6.2439x`) | **`2.1193` / `8.325`** | **`+0.0434`** (`<= +0.15`) | **`100.00%` (`40/40`)** | `1.5102` (`+0.0675`) | **`2.2444`** (`+0.0191 <= +0.02`) | **`87.50%` (`56/64`)** |

### **2. `FP32` Reference Parity, Safety Traps & `T = 32,768` Arena Fit**

| Verification Check | Measured Result | Target / Bound | Status |
| :--- | :---: | :---: | :--- |
| **`B=1` Logit Parity vs. `FP32` `Inkling2LoopForCausalLM`** | **`1.371e-05`** (`cos = 1.0000000`, `1/1` top-1) | `<= 5.0e-5` | **`PASS`** |
| **`B=2 (pos=0..259)` Split-KV Parity Cure (`b_split_cnt=4`)** | **`3.529e-05`** (`cos_min = 1.0000000`, `29.9x` cut vs V2 `1.055e-3`) | `<= 1.0e-3` | **`PASS`** |
| **`B=1 (pos=0..1030, dist>=1024)` Rel-Bias Mask Parity** | **`8.392e-05`** (`cos = 1.0000000`, `1/1` top-1) | `<= 1.0e-3` | **`PASS`** |
| **`B=16 (pos=0)` & `(pos=0..7)` Logit Parity** | **`2.131e-04`** (`16/16` `100%` top-1) · **`4.864e-05`** (`pos=0..7`) | `<= 1.0e-3` & `100%` | **`PASS`** |
| **Compiler & `sm_86` SASS Zero-Spill Audit** | `40` main / `141` bench / `141` shared, `max_regs=48`, `0 B` stack/spill, `0` `LDL`/`STL` | `<= 48` regs, `0` spill/`LDL`/`STL` | **`PASS`** |
| **GPU SECDED, IRIS, Tree Reduce & Rotated-KV Self-Test** | `0/0` clean, `3/3` SEC (`0.0` diff), `3/3` DED halt, `1/1` IRIS, `3/3` runtime traps, `0`-ULP tree, `H_8 x Had.16.3` GPU rt `5.364e-07`, `FP8` `126/126` & `123/123` | All exact / fail-closed | **`PASS`** |
| **C11 `AVX-512` / `AVX2` Hardening & `ASan`/`UBSan`** | `u=129` guard `rc = -2`, `64/64` `GF(2^61-1)` Freivalds, `16x16` AVX2 transpose exact, `0 B` `ASan`/`UBSan` stderr | Fail-closed & clean | **`PASS`** |
| **`T = 32,768` (`K=3`) Live Arena Fit (`3bK/2bV` / `3bK/3bV`)** | `189.62 MiB` / `226.62 MiB` KV, **`6.122 GiB`** VRAM (`1,584` / `1,571` hot slots), `pos=32767` OK, `pos=32768` rejected, `0 B` dyn alloc, `0` Kirchhoff imbalance | `<= 6.20 GiB`, `0 B` alloc | **`PASS`** |

### **3. Throughput & Cache Profile (Matched `t_max_per_b = 64`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)**

| Benchmark Regime (`RTX 3080 Laptop` + `i9-11900H`) | Throughput (`tok/s`) | Static VRAM (`GiB`) | Active Hot Slots | `HYST_2` Hit Rate | Chatter Cut (Filtered / 1-Hit LRU) | Prefetch Recall | Cold Stall Ratio | Dyn Alloc (`1K` Steps) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`B=16 K=3` (`had163_3b3b`, `64` steps / `1,024` tok)** | **`134.07`** (**`+11.0%`** vs `FP32` KV) | `6.122` | `1,614` | `93.36%` | `98.42%` / `98.45%` | `91.49%` | `0.6214` | `0 B` |
| `B=16 K=3` (`fp32_kv`, `64` steps / `1,024` tok) | `120.74` | `6.122` | `1,505` | `91.94%` | `98.64%` / `98.66%` | `90.96%` | `0.6419` | `0 B` |
| **`B=1 K=3` (`had163_3b3b`, `1,000` steps)** | `36.47` | `6.122` | `1,614` | `94.40%` | `95.49%` / `96.54%` | `87.79%` | `0.3439` | `0 B` |
| `B=1 K=3` (`fp32_kv`, `1,000` steps) | **`39.34`** | `6.122` | `1,505` | `93.12%` | `96.38%` / `97.18%` | `87.00%` | `0.3566` | `0 B` |
| **`B=1 K=1` (`had163_3b3b`, `300` steps)** | `81.41` | `6.122` | `1,614` | `89.90%` | `87.24%` / `89.95%` | `88.56%` | `0.3341` | `0 B` |

*(Physical Kirchhoff slot-conservation & bijection imbalance measured **`0`** and clean SECDED errors measured **`0/0`** across all `5` live runs.)*

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** *(logged live via `100 Hz` NVML `nvmlDeviceGetPowerUsage` trapezoidal integration inside [`qing_verification_receipt.json`](qing_verification_receipt.json); `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `unknown_bits = 0`)*:

| Hardware Target | Workload / Regime | Avg Power (`W`) | Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop` | `B=16 K=3` (`had163_3b3b`, `64` steps) | `72.28` | `75.49` | `0.5398` | `1.8526` | `0.153535` | `74.0 °C` | Provisional NVML telemetry (`98.99 Hz`, `757` samples) |
| `RTX 3080 Laptop` | `B=16 K=3` (`fp32_kv`, `64` steps) | `68.17` | `72.62` | `0.5651` | `1.7697` | `0.160730` | `74.0 °C` | Provisional NVML telemetry (`99.08 Hz`, `841` samples) |
| `RTX 3080 Laptop` | `B=1 K=3` (`had163_3b3b`, `1,000` steps) | `75.98` | `77.26` | `2.0833` | `0.4800` | `0.578695` | `74.0 °C` | Provisional NVML telemetry (`99.31 Hz`, `2,723` samples) |
| `RTX 3080 Laptop` | `B=1 K=3` (`fp32_kv`, `1,000` steps) | `75.89` | `77.51` | `1.9290` | `0.5184` | `0.535843` | `75.0 °C` | Provisional NVML telemetry (`99.14 Hz`, `2,520` samples) |
| `RTX 3080 Laptop` | `B=1 K=1` (`had163_3b3b`, `300` steps) | `70.87` | `76.92` | `0.8725` | `1.1461` | `0.072711` | `74.0 °C` | Provisional NVML telemetry (`99.07 Hz`, `366` samples) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Standard `100 Hz` NVML telemetry schema fields logged in [`qing_verification_receipt.json`](qing_verification_receipt.json): `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_mean_c` / `gpu_temp_max_c` / `peak_temp_c`, `throttle_mask`, `unknown_bits`, tagged `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`.)*

## **Getting Started**

Download the full release repository (including root `config.json`, the bit-identical `.slqi` binary, tokenizer assets, verification receipt, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs --local-dir ./Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs
cd ./Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs

# 1. Verify full SHA-256 manifest (100% coverage incl. config.json, .slqi, tokenizers, license, & receipt)
sha256sum -c SHA256SUMS

# 2. Clone the standalone bare-metal C++20 / sm_86 CUDA + i9 AVX-512 runtime engine
git clone https://github.com/Moissanite-Labs/qing.git
```

<details>
<summary>Standalone Stdlib Receipt, Root config.json &amp; .slqi Header Verification (&lt; 10 MiB RAM)</summary>

```python
import hashlib, json, pathlib, struct

root = pathlib.Path(".")
receipt = json.loads((root / "qing_verification_receipt.json").read_text(encoding="utf-8"))
for rel, expected in receipt["file_sha256"].items():
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    assert actual == expected, f"digest mismatch for {rel}: {actual} != {expected}"

cfg = json.loads((root / "config.json").read_text(encoding="utf-8"))
assert cfg.get("model_type"), "missing model_type in root config.json"

with (root / "inkling2_formb.slqi").open("rb") as fh:
    hdr = struct.unpack("<8I10H5I6Q2I", fh.read(128))

assert hdr[0] == 0x534C5149 and hdr[1] == 1 and hdr[2] == 200006, "invalid .slqi header"
print(f"SILQING_2_0_OK files={len(receipt['file_sha256'])} slqi_crc32={hex(hdr[-1])} model_type={cfg['model_type']}")
```

</details>

<details>
<summary>Calibrated H_8 x Had.16.3 Symmetric Lloyd-Max KV Centroids (Disjoint WT2 Validation Split)</summary>

* **`k_3b` (`3-bit` Key, `8` symmetric levels):** `[-2.100003, -1.326328, -0.751046, -0.244545, 0.244545, 0.751046, 1.326328, 2.100003]`
* **`v_3b` (`3-bit` Value, `8` symmetric levels):** `[-2.050597, -1.311245, -0.75273, -0.246743, 0.246743, 0.75273, 1.311245, 2.050597]`
* **`v_2b` (`2-bit` Value, `4` symmetric levels):** `[-1.461594, -0.45419, 0.45419, 1.461594]`

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to design, quantize, compile, verify, and evaluate this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Moissanite Inkling Engine** | **Moissanite Inkling** | Heterogeneous `sm_86` CUDA + `i9 AVX-512` bare-metal runtime engine, quantized KV ring, `.slqi` contract, & tests | [`Moissanite-Labs/qing`](https://github.com/Moissanite-Labs/qing) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` / `Had.16.3` quantization & lattice toolkit | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` CUDA/PTX & Intel `AVX-512`/`AVX2` inference kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Compiler Provenance** | **HoloEmit** | Cross-repo verified zero-spill kernel-emitter reference (separate repository; Moissanite Inkling 2.0 itself is verified via C11/CUDA/`sm_86` SASS audits) | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology & hardware fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

## **Usage, Scope & Honest Limitations**

* **Default KV Profile Selection (`3bK/3bV` Default, `3bK/2bV` Compact, `FP32` Exact Optional):** `H_8 x Had.16.3` `3bK/3bV` (`3.0625 bpw`, `226.62 MiB` @ `32K`) is selected as the default quantized KV profile because it achieves `+0.0124` `WT2` NLL delta, `+0.0009` `Countdown` NLL delta, and `100%` (`40/40`) Passkey Needle retrieval while fitting `T = 32,768` live inside `6.122 GiB` VRAM. Compact `3bK/2bV` (`2.5625 bpw`, `189.62 MiB` @ `32K`, `681.62 MiB` @ `128K`) matches `FP32` `ARC-Easy` (`87.50%` `56/64`) and `100%` (`40/40`) Passkey Needle with slightly higher NLL deltas (`+0.0434` `WT2`, `+0.0191` `Countdown`, `+0.0675` `GSM8K`).
* **Honest Accuracy & Throughput Trade-Offs:** On `GSM8K` (`K=3`, `N=6`), `3bK/3bV` measures `+0.0258` nats vs. `FP32` KV (`1.4685` vs. `1.4427`, `0.0058` above the `+0.02` target). On short-sequence `B=1 K=3` serving (`1,000` steps, matched `t_max_per_b = 64`), quantized-KV rotation/packing overhead yields `36.47 tok/s` and `cold_stall = 0.3439` vs. `39.34 tok/s` (`cold_stall = 0.3566`) in `FP32`-KV mode; at `B=16 K=3` (`t_max_per_b = 64`), quantized KV **outperforms** same-run `FP32` KV by **`+11.0%`** (`134.07` vs. `120.74 tok/s`, freeing KV VRAM for `+109` additional hot expert slots: `1,614` vs. `1,505`), while remaining below the `155 tok/s` laptop target under `68.2–76.0 W` thermal throttling (`74–75 °C`). For short-context latency-critical `B=1` workloads, users can select `kv_mode = 0` (`FP32` KV) at engine creation while using `kv_mode = 2` (`3bK/3bV`) or `kv_mode = 1` (`3bK/2bV`) for long-context (`T = 32K..128K`) or batched `B=16` workloads.
* **Text-Only Archive & Hardware Provenance:** Multimodal vision weights from `thinkingmachines/Inkling-2-Mini` are omitted (text decoder only). All timings and `100 Hz` NVML readings carry `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (`NVIDIA GeForce RTX 3080 Laptop GPU`, `80 W` class; laptop thermal and boost behavior are uncontrolled).
* **License Inheritance:** Inherited **Apache License 2.0** from [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`Copyright 2026 Thinking Machines Lab, Inc.`; derivative `.slqi` archive & verification bundle `Copyright 2026 Moissanite Labs / Foundation-0`; full text in [`LICENSE`](LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](NOTICE_UPSTREAM_LICENSE.txt)).

## **Citation**

```bibtex
@misc{moissanitelabs2026silqing20,
  title={Moissanite Inkling 2.0: Full-128D Rotated Quantized KV Ring, Split-KV Parity Cure, and Hardened Bare-Metal Ampere/AVX-512 Inference for Inkling-2-Mini},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs}}
}
```
