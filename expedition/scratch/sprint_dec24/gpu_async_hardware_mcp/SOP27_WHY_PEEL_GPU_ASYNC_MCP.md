# SOP-27 Why-Peel: `LPI-324b + 325b` Live RTX 3080 (`sm_86`) Async Hardware MCP

**Audited primary artifacts (read-only):** `gpu_async_hardware_mcp/{GPU_ASYNC_HARDWARE_MCP_REPORT.md,sm86_passive_mcp_bench.py,async_telemetry_daemon.py,gpu_live_trace.json}` (`sha256=bb965c5e4bad...`, `21` windows, `858` telemetry samples).

---

## 1. T1-T4 False-Bedrock Sieve Summary

| Surprise (`LPI-324b+325b`) | Tier | Exact Mechanism (`file:line`) & Measured Evidence | Verdict / Repair |
| :--- | :---: | :--- | :--- |
| **`MCP Triton` (`3.702 ms, 48.8 W`) ran `2.16x` slower than `Full Triton` (`1.712 ms, 67.5 W`) despite `4.57x` less weight traffic** | **T1 (Launch Starvation)** | `Full Triton` runs `64` ops/step (`32 x [fused, mul_]`, `52.9 us/layer` GPU > `~22 us` Python dispatch -> **100% overlapped**, `67.5-79.8 W`, `0x4` power-cap). `MCP Triton` explodes to **`~242` eager ops/step** (`~18` FP64 complex ops in `routing()` `:116-127,194-198` + `32 x 7` ops in `projection_stack()` `:222-238`: `fused`, `mul_`, `to(fp32)`, `@u`, `@v`, `.half()`, `add_`). Each gated op finishes in `1-12 us`, so **`~3.27 ms` (`89%`) is pure CPython launch gap**, starving the GPU to `48.8 W`, `0x400`, and `10.3 GB/s` (`3.6%` of `285.9 GB/s` cuBLAS BW)! | **100% T1 artifact** (NOT a sparsity/hardware wall!). Capture 32-layer stack in a **CUDA Graph** + fuse `mul_` + `rank-8` inside `_packed` + run FP32 routing. |
| **`Null Triton` (`3.208 ms, 35.5 W`) beat `MCP Triton` (`3.702 ms`) across all 3 batches** | **T1 (Thermal/Order Confound)** | Both run IDENTICAL `(14, 8, fp32)` code (`242` ops/step, differing only in `table` index `:268`). Because `MCP` is `89%` CPU-dispatch-bound, `i9-11900H` thermal droop (`cpuC=94-97 C`) creates `588-824 us` `p10..p90` swings (vs `59 us` on GPU-bound `Full Triton`), and `B=1 Null` ran first (`win#0`, cool `60 C`) vs `B=1 MCP` (`win#6`, hot `67 C / 97 C CPU`). When `B=32` `MCP` (`win#16`) and `Null` (`win#17`) ran back-to-back at `71 C`, medians were **identical (`4.384 vs 4.384 ms`)**! | Not a routing loss; eliminate CPU dispatch bottleneck with CUDA Graph and interleave paired windows. |
| **Every live decision stayed locked at `(14, 8, fp32)` (`0/858` adaptations)** | **T1 (Deadlocked Thresholds)** | `async_telemetry_daemon.py:67` triggers `(8, 4, fp16)` only at `upper >= 0.98 or gpu_c >= 79 or vram >= 3600`, using desktop `180 W` power normalization (`:51`, impossible on `80 W` laptop -> peak `0.445`), while `sm86_passive_mcp_bench.py:349-352` **pauses to cool whenever `gpu_c >= 75 C`** (making `gpu_c >= 79` unreachable!). Max `SEIG-5` `upper` peaked at `0.9370 < 0.98` (`0/858` triggers). | Calibrate normalizers to laptop envelope (`80 W` TDP, `72 C` soft trigger above `75 C` pause removal) + inject synthetic thermal stress step. |
| **`Full Triton` (`B=32`: `3.379 ms`) tied `cuBLAS` (`3.349 ms`) & `_packed` `B=1/8` MMA padding** | **T3 (Kernel Occupancy)** | `_packed` (`:66-92`) uses `BM=max(16, B)` (`93.75%/50%` zero-padded rows at `B=1/8`) and fixed `num_warps=2` on `(128,)` CTAs (`256` warps / `48` SMs = `5.3` warps/SM), under-occupying `sm_86` once `B=32` turns compute/decode-bound (`W` loads along `BN=32` ARE coalesced `32 B` sectors; scalar `Id+t` gather is broadcast). | Raise `num_warps=4` / `BN=64` at `B>=16` and use warp-level vector GEMV (`dp4a`/FP16 SIMD) for `B=1` decode. |

---

## 2. Exact Breakdown & Quantified Prediction: CUDA Graph + Fused Gated/Rank-8 Triton

### 2.1 Measured Op & Traffic Budget (`32` Layers x `4096 x 4096`)
- **Weight + Residual Traffic:** `Dense cuBLAS FP16` = **`1,073.7 MB`** (`285.9 GB/s` at `B=1`, `3.756 ms`); `Full Triton 2-bit` = **`134.2 MB`** (`79.3 GB/s`, `1.693 ms`); `MCP Triton` (`14/64` tiles = `29.36 MB` + `rank-8 FP32` `U, V` = `8.39 MB`) = **`37.75 MB`** (`3.56x` less than `Full`, `28.4x` less than `cuBLAS`, yet measured `10.3 GB/s` due to launch gaps!).
- **Launch-Gap Accounting (`B=1` `MCP Triton` `3.678 ms` event time):**
  1. True GPU compute+memory core (`14/64` of `Full Triton`'s `1.693 ms` + `8.39 MB / 285.9 GB/s` rank-8): **`0.370 + 0.029 = 0.399 ms`** (`10.8%`).
  2. `routing()` (`18` eager FP64 complex128 ops, `1/64` FP32 throughput on `sm_86` + `unbind()`): **`~0.25-0.35 ms`** (`~8%`).
  3. **`32 x 7 = 224` eager layer kernel dispatches (`~13.5 us/op` CPU gap + 64 temporary FP32/FP16 allocations in `:236`)**: **`~2.95-3.05 ms`** (**`~81%` of total step time!**).

### 2.2 Predicted Wall Time Under CUDA Graph + Fused `_packed_rank8` Kernel (`1` Graph Launch, `32` Fused Kernels)
Eliminating `242 -> 1` host launches via `torch.cuda.CUDAGraph`, fusing `scale` + `x @ u @ v` (`FP16` or FP32 accum inside epilogue, cutting `7 -> 1` kernels/layer and `0` intermediate allocs), and converting routing to a single fused FP32 kernel (`~0.03 ms`, plus `~0.10-0.22 ms` graph+epilogue floor):

| Batch | Measured `cuBLAS` FP16 | Measured `Full Triton` | Measured `MCP Triton` | **Predicted `MCP` (CUDA Graph + Fused)** | **Speedup vs `cuBLAS`** | **Speedup vs `Full Triton`** |
|---:|---:|---:|---:|---:|---:|---:|
| `1` | `3.756 ms` | `1.693 ms` | `3.678 ms` | **`0.50 - 0.65 ms`** | **`5.8x - 7.5x`** | **`2.6x - 3.4x`** |
| `8` | `3.968 ms` | `1.797 ms` | `3.654 ms` | **`0.52 - 0.67 ms`** | **`5.9x - 7.6x`** | **`2.7x - 3.4x`** |
| `32` | `3.314 ms` | `3.351 ms` | `4.460 ms` | **`0.86 - 1.01 ms`** | **`3.3x - 3.8x`** | **`3.3x - 3.9x`** |

- **Immediate Next-Step Action (Minimal 3-Change Fix):** (1) Capture `projection_stack` per `(tile_budget, active_rank)` pair (`2` graphs: `(14, 8)` & `(8, 4)`) in `CUDAGraph` with fused FP32 routing + fused scale/rank-8 epilogue; (2) fix `async_telemetry_daemon.py:51,67` to `80 W` laptop TDP & `71 C` soft switch (removing the `75 C` cooling mask that prevented `79 C` firing); (3) re-run paired interleaved windows (`Null` vs `MCP` back-to-back) to measure true adaptive steering gain cleanly.
