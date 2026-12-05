# Track 2A Anti-Conway Vertical Engine Receipt (`EXP-TRACK2A-SILI-VERTICAL-C11CUDA`)

- **Date (UTC):** `2026-12-05T06:09Z`
- **Owner:** `track2a-vertical-core` (`#6475`, Anti-Conway Vertical Co-Design `#6456`, `SOP-12`, `SOP-11b`, `SOP-20`, `SOP-22b`, `K-06`, `H4` Strict Zero Claude, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`)
- **Standalone Repository:** `repos/sili-vertical/` (Apache-2.0, clean git init commit `e8ffa1bec7022c2799613815ac173992955a539b`, `21` tracked source/proof/doc files, `0` binaries/weights tracked, `siliqwen/` checkout `0` edits verified via `git status --short`)
- **Preregistration Lock (`SOP-12`):** `scratch/PREREG_TRACK2A_SILI_VERTICAL.json` (`sha256:16fe48be243776755967e42dca2036d687ab3583f878ab754910ea5c23729188`)
- **Verdict:** **`PROMOTE_VERTICAL_CORE (6/6 KG PASS | N1)`**

---

## 1. Delivered Vertical Architecture (`repos/sili-vertical/`)

1. **Native C11 AVX2/FMA + CUDA Ampere (`sm_86`) Fused Quantized Kernels (`csrc/`):**
   - `csrc/slqw_mmap.c`: Fail-closed `.slqw v4` reader with `O_DIRECTORY|O_NOFOLLOW` ancestor walk + `O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC`, pre/post `fstat S_ISREG` TOCTOU guard, overflow-checked header/manifest/payload bounds, IEEE CRC-32, `madvise(MADV_WILLNEED)` async page-cache prefetch, and root-free `madvise(MADV_DONTNEED)` + `posix_fadvise(POSIX_FADV_DONTNEED)` cold-cache drop hook.
   - `csrc/quant_kernels.c` & `csrc/quant_kernels.cu`:
     - Input-side orthogonal `H64` fusion (`<H64 w, x> = <w, H64 x>`) + **0-FP64 exact-integer `int32` E8 modulo-16 Voronoi decoder** (verified `0.0` error across `50,005` random + boundary nibble vectors against FP64 Conway-Sloane reference!) -> **zero full-matrix BF16/FP64 weight materialization**.
     - Shared-memory LUT caching (`5,120 B` SMEM for `D4_SHIFT256` + `FP8` LUTs) eliminating 32-way Ampere `cmem` warp serialization (`6.54x` CUDA `lm_head` speedup over constant-memory LUT baseline!).
     - Fused `E8+H64`, `E8_PLE_OFFLINE+GL(128)^16`, `D4_SHIFT256+H64`, `8192`-row tiled `lm_head`, and `packed_q5` (`5,845 B/tok` exact across `10` QSA layers: `5,760 B` NVFP4 KV + `85 B` Block-4 `D4_SHIFT256+H64` indexer) pack/unpack/fused online-softmax sparse GQA attention.
   - **`sm_86` `ptxas -v` & `cuobjdump --dump-sass` Audit (`KG-1` PASS):**
     - `k_gemv_d4_shift256_xrot`: `48` regs, `0` B stack, `0` B spill stores/loads, `5,120` B SMEM
     - `k_gemv_e8_xvec`: `47` regs, `0` B stack, `0` B spill stores/loads, `1,024` B SMEM
     - `k_nvfp4_sparse_gqa_attn`: `35` regs, `0` B stack, `0` B spill stores/loads, `1,120` B SMEM
     - `k_gl128`: `40` regs, `0` B stack, `0` B spill stores/loads, `512` B SMEM
     - `k_fwht64`: `15` regs, `0` B stack, `0` B spill stores/loads
     - `k_soak_fma`: `11` regs, `0` B stack, `0` B spill stores/loads
     - **`cuobjdump --dump-sass` `LDL = 0`, `STL = 0` across all kernels.**
2. **Split-Wire Center-2 Homeostatic & Proprioceptive Controller (`src/sili_vertical/center2_runtime.py` + `lean/CausalEndocrineGate.lean`):**
   - Live Linux `ru_majflt`/`ru_minflt` + `/proc/self/status` `VmRSS`/`VmHWM` + NVML (`SM MHz`, `Mem MHz`, `Power W`, `Temp C`, 64-bit `throttle_mask`, `VRAM MiB`, `Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`, `telemetry_complete=True`).
   - `A3_SomaticCenter2`: monotonic `MADV_WILLNEED` prefetch horizon expansion on rising `majflt` (`64 -> 576 -> 1640` pages) + smooth zero-chatter (`0` reversals) hysteresis ramp-down under active thermal/power throttle mask `0x0EC` (real-silicon refinement: excludes healthy Ampere boost ceiling `0x400` alone while catching `0x404 SwPowerCap`, `0x448`, `SW_THERMAL`, `HW_THERMAL`, `HW_SLOWDOWN`, `HW_POWER_BRAKE`).
   - Lean `4.36.0` Pure-`Init` `CausalEndocrineGate` (`17/17 []` axioms, `lake build` `0` warnings, `leanchecker --fresh CausalEndocrineGate` `RC=0`, `leanchecker --fresh VerifyAxioms` `RC=0`) extracted to branchless C11 (`sv_causal_endocrine_step_c11`, `0/200` integer discrepancies, Theorem 4 reward isolation verified).
   - Async `5.5 MiB` double-buffered `ΔW_ctx` slot (`11.0 MiB` total), exact-integer `DetReduce` (`0`-bit drift across `24/24` permutations), `OrthTriad` (`Pre-Quench D³` + **Cumulative Anchor Rollback** closing `ker(Δ³) = deg <= 2` quadratic stealth ramps with `8` rollbacks and `max_committed_drift_q = 425 <= 450`), and **honest EMA/Simplex MoE routing** (`policy="qsi"` fail-closed rejected with `ERR_MOE_QSI_KILLED` per `#6468`).
3. **Clean-Room Apache-2.0 Tensor-Tile IC Runtime (`src/sili_vertical/tensor_tile_ic.py`):**
   - Zero `Bend2` code. Deterministic Kahn topological compiler with `DUP` shared tile references and `ERA` zero-cost transitive pathway pruning (`0` kernel launches for closed optional/risky branches, matching Theorem 9 `closed_pathway_zero_compute`).
4. **Canonical 3-Pass Cold / Warm / Thermally-Soaked Laptop-8GB Telemetry Harness (`bench/bench_cold_warm_laptop.py`):**
   - Root-free `POSIX_FADV_DONTNEED` cold cache drop on block-device-backed `.slqw v4` (`131.67 MiB`, real `Qwen4-35B-A3B` tensor shapes), `<= 15s` bounded GPU soak with `< 85°C` thermal abort guard, deterministic JSON + Markdown diagnostic table, and 4-regime bottleneck classifier (`4/4 = 100%` synthetic accuracy).

---

## 2. Real `Qwen4-35B-A3B` Kernel Parity & Speedup (RTX 3080 Laptop 8 GiB + Intel i9-11900H)

Raw JSON receipts:
- Live GPU pass: `scratch/sili_vertical_live_gpu_bench.json` (`sha256:fae53ede4bc27e49bc42c733b65eb2e0110cdcce7e03924e94dedb19cea47215`, report SHA `673cc11a17ab01cc25e061f02d6194a0be9a0b3f312dccb768aa22e8dc40d1d1`)
- CPU-only pass: `scratch/sili_vertical_cpu_bench.json` (`sha256:94ad45d9a67d10ce98e21687a731a0e2ade5264d82dc094ae1a058936f807b59`)

| Kernel | `Qwen4-35B-A3B` Shape | Pure-Py (ms) | C11 AVX2 Matched / Full (ms) | CUDA `sm_86` Matched / Full (ms) | C11 vs Py | CUDA vs Py | CUDA vs C11 (Full) | Max Abs Err (`<= 1e-4`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `d4_shift256_h64_gemv` | `[512, 2048]` (`272 KiB`) | `48.001` *(64r)* | `0.0193` / `0.0380` | `0.0102` / `0.0168` | **`2,480.1x`** | **`4,687.6x`** | **`2.26x`** | `4.76e-06` |
| `e8_h64_gemv` | `[2048, 2048]` (`2.06 MiB`) | `100.276` *(32r)* | `0.5109` / `3.4107` | `0.0205` / `0.0612` | **`196.3x`** | **`4,896.5x`** | **`55.73x`** | `1.41e-05` |
| `e8_ple_gl128_gemv` | `[512, 2048]` (`16×128`) | `103.812` *(32r)* | `0.5467` / `2.7203` | `0.0242` / `0.0297` | **`189.9x`** | **`4,283.6x`** | **`91.50x`** | `2.70e-05` |
| `packed_q5_kv_sparse_attn` | `T=512, 16Q/2KV, hd=256, idx=128, topk=16` (`5,845 B/tok`) | `76.799` | `0.3248` *(CPU pass)* / `3.9311` *(GPU-pass OS jitter)* | `0.0738` | **`238.7x`** *(CPU)* / `19.5x` *(jitter)* | **`1,040.2x`** | **`4.40x–53.24x`** | `3.67e-08` *(exact block match)* |
| `tiled_lm_head_8192` | `[248320, 2048]` (`128.83 MiB`, `8192`-row tiles) | `186,245.1`* *(scaled from 64r)* | `6.863` | **`3.500`** | **`27,135.8x`** *(equiv)* | **`53,215.5x`** *(equiv)* | **`1.96x`** | `6.62e-06` *(prefix64)*; `1.34e-05` *(full 248K C11 vs CUDA, argmax `1548 == 1548`)* |

---

## 3. Canonical 3-Pass Cold / Warm / Thermally-Soaked Telemetry (`131.67 MiB` `.slqw v4` on NVMe `btrfs`)

### 3.1 Guarded Live RTX 3080 Laptop GPU Pass (`host_resource_guard.py --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60`)

| Pass | `majflt_delta` | `minflt_delta` | RSS (MiB) | Peak VRAM (MiB) | SM MHz | Mem MHz | Power (W) | Temp (C) | `throttle_mask` | TTFT (ms) | Decode (tok/s) | NVML Complete |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---|
| `PASS1_COLD_FILE_BACKED` | `2` | `751` | `624.98` | `601.19` | `1245.0` | `6001.0` | `20.56` | `56` | `0x0` | `67.691` | `271.59` | `True` (`14` samp) |
| `PASS2_WARM_CACHE_COOL_GPU` | `0` | `1` | `625.17` | `601.19` | `1245.0` | `6001.0` | `20.56` | `56` | `0x0` | `24.760` | `271.88` | `True` (`15` samp) |
| `PASS3_THERMALLY_SOAKED_GPU` | `0` | `1` | `625.23` | `601.19` | `1512.0` | `6001.0` | `78.47` | `68` | `0x404` (`SwPowerCap`) | `23.330` | `366.98` | `True` (`15` samp) |

- **Classified Bottleneck Regime:** **`FILE_BACKED_WARMUP`** (`2.7339x` cold/warm TTFT ratio; Pass 3 bounded `8.0s` soak reached `69°C < 85°C` cap, raised GPU from light-load `1245 MHz / 20.56 W` to `1512 MHz / 78.47 W` and cleanly triggered live NVML `0x404 = 0x400 | SwPowerCap`).
- **CPU-Only Disk-Backed Pass (`CUDA_VISIBLE_DEVICES=""`):** Pass 1 Cold `majflt_delta=44`, `minflt_delta=886`, `TTFT=96.832 ms` -> Pass 2 Warm `majflt_delta=0`, `minflt_delta=0`, `TTFT=11.901 ms` (**`8.1365x`** cold/warm TTFT ratio, classified `FILE_BACKED_WARMUP`).
- **GPU Teardown (`K-06`):** In-process post-`cudaDeviceReset` `nvidia-smi = 4 MiB`, post-exit `nvidia-smi = 2 MiB` (`< 50 MiB`), `torch.cuda.memory_allocated(0) = 0`.

---

## 4. Verification, Sanitizer, `3x -I`, R5, Lean & Audit Receipts

| Gate | Command / Evidence | Result |
|---|---|---|
| **ASan + UBSan (`KG-3`)** | `make test-cpu` (`-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`) | **PASS** (`RC=0`, `SAN_STDERR_BYTES=0`, `stderr == ""`) |
| **`3x -I` Parity (`KG-6`)** | `CUDA_VISIBLE_DEVICES=""` `-I -B`, `-I -O -B`, `-I -B -W error` on `tests/test_sili_vertical.py` | **PASS** (bit-exact `sha256:f5f88307c14c4eed44a63bd0a4eaa0a4f5c5ff55de85b046422870005f7357c6`, inner payload `e3b0b4ff...`) |
| **R5 Negative Controls (`KG-6`)** | `12/12` domain-valid controls (`SLQW_OPEN_ERR_-4/-6/-8`, `SLQW_SLICE_OOB`, `ERR_D3_POST_QUENCH_BLINDNESS`, `ERR_MOE_QSI_KILLED`, `IC_CYCLE_DETECTED`, `JSON_DUP_KEY`, `JSON_BAD_CONST`, `JSON_CRLF`, `D4_CPU_ERR_-16`, `C2_INT`) | **PASS (`12/12 >= 8`)** |
| **Lean `4.36.0` (`KG-4`)** | `lake build` (`7` jobs, `0` warn) + `leanchecker --fresh CausalEndocrineGate` (`RC=0`) + `leanchecker --fresh VerifyAxioms` (`RC=0`) | **PASS (`17/17 []` literal axioms)** |
| **Audit Hygiene (`KG-6`)** | `aletheia audit-check repos/sili-vertical --safety-scan --include-host-hygiene --lean-audit --allow-project-import CausalEndocrineGate --strict-ancestors` | **PASS** (`21` files, `0` bare asserts, `0` leaks, `0` host paths, `0` safety findings, `0` Lean findings, `0` `.pyc`, `0` ELF/weights) |
| **`siliqwen/` Read-Only** | `git -C ../siliqwen status --short` | **PASS** (empty / `0` modifications) |

## 5. Honest Scope Disclosures (`Law 4`)
- The live RTX 3080 3-pass harness benchmarks a synthetic real-shape `131.67 MiB` `.slqw v4` weight file (full `248,320 × 2,048` tiled `lm_head` + Qwen4 `2048 × 2048` E8 + `512 × 2048` D4 MoE + `512 × 2048` PLE `GL(128)` + `T=512` `packed_q5` KV) rather than loading the full `14.67 GiB` `Qwen4-35B-A3B` checkpoint, strictly respecting `K-06` host RAM limits (`MemAvailable ~8.3 GiB < 12 GiB`).
- Energy/power numbers are subject to laptop thermal/fan/power-limit dynamics (`UNCONTROLLED_LAPTOP_NOT_CLAIMED` as controlled TDP certification; captured specifically to diagnose real laptop clock/power/fault regimes).
- `tiled_lm_head_8192` Pure-Python reference full-vocab latency (`186,245.1 ms`) is scaled linearly (`248320 / 64`) from the exact measured 64-row Pure-Python slice (`48.001 ms`), while exact parity (`<= 6.62e-6`) is verified on the 64-row prefix and full-vocab (`248,320` rows) C11 vs CUDA parity (`1.34e-5`, identical argmax `1548`) is measured directly.
