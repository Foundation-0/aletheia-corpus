# Track S180b (`EXP-Q74d`) — Live RTX 3080 `sm_86` Bare-Metal C++20/CUDA `SiliNative` / `HoloSphere-V5` Benchmark Stage-1 Report

- **Track / Queue / Preregistration:** `TRACK-S180B` (`EXP-Q74d`) / [`PREREG_W22_SILINATIVE_GPU.json`](PREREG_W22_SILINATIVE_GPU.json) (`SHA-256: 5768f5a5fd2ee14ccf48b907fc8ee81a1348b04cd9dd2ac389e45048d6736410`)
- **Hardware & Execution Policy:** Live `NVIDIA GeForce RTX 3080 Laptop GPU` (`sm_86`, CUDA `13.4` / `nvcc V13.4.92`), pure C++20/CUDA binary (`ZERO` Python/PyTorch in benchmark binary; compiled temporarily to `/tmp/s180b_bench` and deleted post-run: `ELF = 0`, `WEIGHTS = 0`, `__pycache__ = 0`; `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`SHA-256: 4a9490523454e70c1290c0847c43559608bbf397d3087b9a3d3b56860c892124`, `deterministic_payload_sha256: f83ebff3bbb287642ff8294cd1e5031c6fe74458269a5a65486beec48cff5b8f`)
- **Overall Stage-1 Disposition:** **`PARTIAL_PROMOTE_OR_SELECTIVE`** (`KG-CU1 = PROMOTE_TO_STAGE2`, `KG-CU2 = KILL_FALSIFIED`, `KG-CU3 = PROMOTE_TO_STAGE2`)

---

## 1. Stage-1 Kill-Gate Scorecard (Honest Law-4 Live Silicon Results)

| Gate | Scope & Method | Measured Live `sm_86` Result | Verdict |
|---|---|---|---|
| **`KG-CU1`** | Zero-spill `nvcc -O3 -std=c++20 -arch=sm_86 --Werror all-warnings` (`16` kernels), live `[16,11,4]` `1-LOP3 + 5-POPC` SECDED, `G-ALIGN-3` vs FP64 (`7` shapes), `G-ALIGN-2` `10,000` vectors + `4` singular corners | **`16/16` kernels `0 B` stack, `0 B` spill, `0` `LDL`/`STL`**, max SMEM `20,480 B`; **`2,048/2,048`** SECDED (`16/16` SEC healed `8.45e-8`, `3/3` DED caught + `SafeHalt`); `7/7` FP32 shapes **`<= 1.19e-7 < 1e-5`**; `10,000` Woodbury vectors **`4.38e-8`** norm2 drift (`1.15e-8` FP64 err) & `4/4` corners `<= 4.50e-7` | **`PROMOTE_TO_STAGE2`** |
| **`KG-CU2`** | Fused `G-ALIGN-3` (`s180_fp32_r8`, `s180_dp4a_r8`, `s180b_fp32_r32`) vs Unfused Two-Kernel Baseline (`7` shapes, `AB/BA` `2x500` trials, CUDA-Event & CUDA-Graph) + `G-ALIGN-2` Cayley-Woodbury vs Euclidean LoRA (`D=512, 1536`) | **`s180_dp4a_r8` beats unfused FP32 by `1.143x–1.644x`** (`6/7` shapes `>= 1.15x`), **HOWEVER `s180_fp32_r8` (`0.831x–1.143x`) and `s180b_fp32_r32` (`0.814x–1.200x`) FAIL `>= 1.15x` in CUDA Graph**, and **`G-ALIGN-2` Woodbury costs `+180.0%` (`D=512`) / `+308.9%` (`D=1536`) vs Euclidean LoRA (`> 15%`)** | **`KILL_FALSIFIED`** *(Obstruction elevated!)* |
| **`KG-CU3`** | Pure C++20 Static-Arena `CUDA Graph` full `HoloSphere-V5` `6L` decode (`6L, D=512, H=16, d_ff=800, vocab=256`, `54` `A_16` layers / `936,960` blocks + `6` Woodbury + `Monarch-2`), boot contract, `0`-malloc proof, `30 kHz` PLC `ScanCycle` | **`1,443.55 tok/s` (`0.6927 ms/tok` median, `0.7080 ms/tok` p95)**; boot contract **`0.6687 ms` median (`< 2 ms`, `3.831 ms` cold init)**; exact **`1,240,064 B`** static arena (`610,308 B` snapshot); **`0 B` host `mallinfo2` & `0 B` VRAM delta** across `1,000` decode steps; **`5/5` PLC checks** incl. live GPU DED -> `0`-cycle `SafeHalt` | **`PROMOTE_TO_STAGE2`** |

---

## 2. `KG-CU1`: Zero-Spill Compile & Live `sm_86` Numerical / SECDED Parity (`PROMOTE_TO_STAGE2`)

- **Compiler & SASS Gate (`16 / 16` Kernels):** Compiled [`s180b_silinative_bench.cu`](s180b_silinative_bench.cu) (directly `#include`-ing unmodified S180 [`silinative_a16_lora4_sm86.cu`](../track-s180-silinative-holosphere-s1/silinative_a16_lora4_sm86.cu) and S159 [`s159_monarch2_head_launcher_sm86.cu`](../track-s159-holosphere-v4-15m-flagship/s159_monarch2_head_launcher_sm86.cu)) with `nvcc 13.4.92 -O3 -std=c++20 -arch=sm_86 --ptxas-options=-v --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror`:
  - **`0 B` stack frame**, **`0 B` spill stores**, **`0 B` spill loads**, **`0` `LDL`**, **`0` `STL`** across all `16` kernels (`max_registers = 110`, `max_smem_bytes = 20,480 <= 20,480`).
- **Live `[16, 11, 4]` `1-LOP3 + 5-POPC` SECDED + `.sys` Razor Canary (`128 x 256` = `2,048` Codewords):**
  - **Clean Sweep:** `2,048 / 2,048` codewords checked -> `0` SEC, `0` DED, FP32 vs FP64 `max_err = 8.4468e-8 < 1e-5`.
  - **Live 1-Bit SEC Healing:** `16 / 16` nibble LSB positions (`j = 0..15`) healed inline on `sm_86` with `sec_count_u32 = 1`, `ded_count_u32 = 0`, and `max_err = 8.4468e-8 < 1e-5`.
  - **Live 2-Bit DED Detection:** `3 / 3` double-bit fault pairs (`(0,1), (3,13), (7,15)`) flagged `ded_count_u32 = 1` via `.sys` atomic canary (`last_syndrome_u32` nonzero & even) and triggered `WatchdogAction::SAFE_HALT_DED_ROLLBACK` in `plc_scan_cycle_step`.
- **Fused `G-ALIGN-3` FP32 vs FP64 Host Parity Across All `7` Layer Shapes:**

| Family | `(M, K)` | `s180_fp32_r8` Max Err | `s180b_fp32_r32` Max Err | `s180_dp4a_r8` Max Err (INT8 act) | Gate `< 1e-5` (FP32) |
|---|---|---:|---:|---:|---|
| `HoloSphere-V4 15M` | `(512, 512)` | `8.969e-8` | `8.969e-8` | `3.967e-3` | `PASS` |
| `HoloSphere-V4 15M` | `(800, 512)` | `8.069e-8` | `8.069e-8` | `3.818e-3` | `PASS` |
| `HoloSphere-V4 15M` | `(512, 800)` | `8.078e-8` | `8.078e-8` | `3.860e-3` | `PASS` |
| `Qwen2.5-1.5B` | `(256, 1536)` | `8.206e-8` | `8.206e-8` | `3.109e-3` | `PASS` |
| `Qwen2.5-1.5B` | `(1536, 1536)` | `1.021e-7` | `1.021e-7` | `3.865e-3` | `PASS` |
| `Qwen2.5-1.5B` | `(8960, 1536)` | `1.098e-7` | `1.098e-7` | `4.117e-3` | `PASS` |
| `Qwen2.5-1.5B` | `(1536, 8960)` | `1.185e-7` | `1.185e-7` | `4.015e-3` | `PASS` |

- **`G-ALIGN-2` `8x8` Cayley–Woodbury Unit-Norm Invariance (`D = 512`, `alpha = 0.85`):**
  - `10,000` random unit vectors: `max | ||y||^2 - ||x||^2 | = 4.3758e-8 < 1e-5` and `max |y_gpu - y_fp64| = 1.1453e-8 < 1e-5` (matched Euclidean additive LoRA negative control drifted up to `11.5977`!).
  - Singular corner cases: `top_left_4x4_zero` (`0.0` drift, `0.0` err), `zero_a_b` (`0.0` drift, `0.0` err), `collinear_a_eq_b` (`4.501e-7` drift, `5.662e-7` err), `high_alpha_scale_4p0` (`1.242e-9` drift, `8.275e-9` err).

---

## 3. `KG-CU2`: Fused `G-ALIGN-3` vs Unfused Two-Kernel & `G-ALIGN-2` Overhead (`KILL_FALSIFIED` — Real Silicon Obstructions Uncovered)

Measured on live RTX 3080 (`sm_86`) with `100` warmup + `1,000` (`AB/BA` `500 + 500`) trials per arm across both direct CUDA events and `CUDA Graph` execution:

### 3.1 Fused `G-ALIGN-3` vs Unfused Two-Kernel Baseline (`CUDA Graph` Median Latency, `us`)

| Shape `(M, K)` | Unfused `r8` (`us`) | Fused `s180_fp32_r8` (`us`) | Speedup (`fp32_r8`) | Fused `s180_dp4a_r8` (`us`) | Speedup (`dp4a_r8`) | Unfused `r32` (`us`) | Fused `s180b_fp32_r32` (`us`) | Speedup (`r32` matched) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `(512, 512)` | `7.168` | `7.168` | `1.000x` | **`6.144`** | **`1.167x`** | `10.240` | `9.216` | `1.111x` |
| `(800, 512)` | `8.192` | `7.168` | `1.143x` | `7.168` | `1.143x` | `9.216` | `8.032` | `1.147x` |
| `(512, 800)` | `9.216` | `9.216` | `1.000x` | **`7.136`** | **`1.291x`** | `12.288` | `10.240` | **`1.200x`** |
| `(256, 1536)` | `10.240` | `9.024` | `1.135x` | **`8.000`** | **`1.280x`** | `17.408` | `15.360` | `1.133x` |
| `(1536, 1536)` | `15.360` | `15.360` | `1.000x` | **`9.344`** | **`1.644x`** | `18.432` | `16.384` | `1.125x` |
| `(8960, 1536)` | `60.416` | `72.704` | **`0.831x`** | **`41.984`** | **`1.439x`** | `58.368` | `71.680` | **`0.814x`** |
| `(1536, 8960)` | `63.488` | `69.632` | **`0.912x`** | **`48.128`** | **`1.319x`** | `88.064` | `88.064` | `1.000x` |

*(Direct CUDA-event medians for `s180_fp32_r8` vs unfused `r8`: `1.125x`, `1.241x`, `1.250x`, `1.231x`, `1.067x`, `0.857x`, `0.926x`.)*

### 3.2 `G-ALIGN-2` Cayley–Woodbury vs Euclidean Additive LoRA (`<<<1, 256>>>`)

| `D` | Event Euclid (`us`) | Event Woodbury (`us`) | Event Overhead | Graph Euclid (`us`) | Graph Woodbury (`us`) | Graph Overhead | Gate `<= 15%` |
|---:|---:|---:|---:|---:|---:|---:|---|
| `512` | `5.120` | `15.120` | `+195.3%` | `5.120` | `14.336` | **`+180.0%`** | **`FAIL`** |
| `1536` | `6.144` | `20.480` | `+233.3%` | `5.216` | `21.328` | **`+308.9%`** | **`FAIL`** |

### 3.3 Why `KG-CU2` Failed on Live Silicon (Two Exact Engineering Obstructions)

1. **Obstruction 1 — Register Occupancy & Redundant `A_rot @ x_rot` L2 Traffic (`s180_fp32_r8`):**
   - `unfused_a16_h4_gemv_sm86` uses **`48` registers** (full `sm_86` occupancy), whereas fusing `A_rot` + `B` inside `silinative_a16_h4_lora4_fp32_gemv_sm86` raises register usage to **`100` registers** (`110` for `r32`), halving SM occupancy!
   - Furthermore, on `(8960, 1536)`, `1,120` CTAs (`280` for `r32`) each recompute `u = A_rot @ x_rot` (`24 KiB` * `1,120` = **`26.9 MB`** L2 reads + extra `__syncthreads()`), costing **`+12.3 us` (`0.831x` regression)** vs unfused `48`-reg `A_16` (`60.4 us` total with `70`-CTA `unfused_lora4_add_sm86`).
   - By contrast, **`s180_dp4a_r8`** uses INT8 `dp4a.s32.s32` in the bulk dot to outrun the unfused FP32 baseline by **`1.167x–1.644x`** on `6/7` shapes (at ~`4e-3` INT8 activation approximation).
2. **Obstruction 2 — Serial Warp-0 `8x8` Gauss-Jordan Latency Wall (`+180% to +309%` Overhead):**
   - `silinative_cayley_woodbury_r4_sm86` runs `8` columns x `8` rows of partial-pivoted Gauss-Jordan sequentially on Warp `0` with `24` `__syncwarp()`s + `8` serial FP32 divisions while Warps `1..7` wait idle at `__syncthreads()`, plus `9` `warp_sum_32` reductions vs `4` in `euclidean_lora_r4_sm86` — adding `9.2–16.1 us` fixed latency on a `5.1–5.2 us` kernel.

---

## 4. `KG-CU3`: `HoloSphere-V5` `6L` Pure-C++20 Static-Arena `CUDA Graph` Decode (`PROMOTE_TO_STAGE2`)

- **Full `6L` Pipeline Exercised (`6L, D=512, H=16, d_ff=800, vocab_out=256`):** `silinative_inject_byteconv4_sm86` -> `6` layers of (`9` fused `G-ALIGN-3` `A_16+Rank4` GEMVs + `vring_step` + `vring_mix` + `G-ALIGN-2` `silinative_cayley_woodbury_r4_sm86` + `silinative_cayley_su2_sfast_step_sm86` + `swiglu_mul` + `2x sphere_resid`) -> `holosphere_v4_monarch2_bias_fwht_head_sm86` -> `argmax_256` (`54` `A_16` layers = `936,960` blocks).
- **Throughput (`1,000` measured steps after `100` warmup):** **`1,443.55 tok/s`** (**`0.6927 ms/tok` median**, `0.7080 ms/tok` p95), `0` SEC / `0` DED errors.
- **Boot Contract Self-Test (`50` trials, full `6L` SECDED sweep + `.sys` Razor canary):** **`0.6687 ms` median** (`0.6792 ms` p95) `< 2.0 ms` (`3.8308 ms` cold `cudaMalloc` + `cudaGraphInstantiate` + 1st boot step).
- **Static Zero-Malloc Arena Proof:** Exact **`1,240,064 B`** slab (`610,308 B` state snapshot), **`0 B` host heap delta (`mallinfo2`)** and **`0 B` CUDA VRAM delta (`cudaMemGetInfo`)** across `1,000` decode steps.
- **`30 kHz` PLC `ScanCycle` (`33,333 ns`):** All `5/5` checks passed (`CONTINUE`, `FT_RMP` slew cap, `FT_PIWL` zero-lag reversal, `33,334 ns` deadline overrun `SafeHalt`, and **live GPU DED injection -> `.sys` Razor canary -> `0`-cycle `SAFE_HALT_DED_ROLLBACK` `-2`**).

---

## 5. `SOP-22` (`CS-31`) Stage-2 Forward Unlocks From Obstructions

| Unlock | Concrete Target Driven by `KG-CU2` Findings | Stage-2 Kill Gate |
|---|---|---|
| **`U-1` Compute `u = A_rot @ x_rot` Once** | Replace per-CTA `A_rot` recomputation with a lightweight `u[4]` pre-kernel (or persistent tile) + low-reg `A_16` bulk consuming `u` in epilogue | `>= 1.15x` over unfused FP32 on `(8960, 1536)` & `(1536, 8960)` at `<= 64` regs |
| **`U-2` Warp-Parallel `8x8` Woodbury / Cayley Fusion** | Parallelize `8x8` elimination across 8 warps (1 row/warp, 0 inter-warp idle) or fold `U(I - 0.5 V^T U)^{-1}(V^T x)` into the linear epilogue | Woodbury overhead `<= 15%` (`<= 0.8 us` delta) vs Euclidean LoRA at `D=512, 1536` |
| **`U-3` Native `dp4a` `HoloSphere-V5` `6L` Graph** | Wire `s180_dp4a_r8` (`1.44x–1.64x` speedup) + `QKC`/`SwiGLU` horizontal fusion into the `6L` V5 CUDA Graph | Sub-`0.45 ms/tok` (`> 2,200 tok/s`) at `0` spills and `< 1e-2` task perplexity parity |

---

## 6. Provenance & File Digests (`track-s180b-silinative-gpu-s1/`)

- **Hygiene:** `ELF = 0`, `WEIGHTS = 0`, `__pycache__ = 0`, `symlinks = 0`, `0` bare `assert`s, `0` unseeded RNGs, `/tmp/s180b_bench` deleted post-run.

| File | Role | SHA-256 |
|---|---|---|
| `PREREG_W22_SILINATIVE_GPU.json` | Locked preregistration (`EXP-Q74d`) | `5768f5a5fd2ee14ccf48b907fc8ee81a1348b04cd9dd2ac389e45048d6736410` |
| `s180b_silinative_bench.cu` | Pure C++20/CUDA live `sm_86` benchmark | `f407a7d2c9960580ed1c979d3fcf8ed8890a0c749fdea07e3755cf33dae49d44` |
| `verify_s180b_gpu.py` | Runner & R1-R5 CPU/GPU verifier | `0a66d34b09b708cee5b122759d0d80a3cb0c9d472b8266f08535eea3d5b4c90c` |
| `test_s180b_stage1.py` | R5 must-fail & `3x -I` test suite | `cc401c34e9d343653417500c9ca8885c529c5608ff3a92afd7da082c062db8e0` |
| `STAGE1_VERDICT.json` | Deterministic Stage-1 verdict JSON | `4a9490523454e70c1290c0847c43559608bbf397d3087b9a3d3b56860c892124` |
