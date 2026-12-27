## Verification of Priority 4 and Wave 4 Fixes

- **Telemetry helper (`Moissanite-Labs/sense#22`, `c5c3c46`):** `SHA256SUMS` matches `6/6`, `m1max_sense.py math-check` passes `7/7`, and `test_m1max_sense.py` passes across `-I -B`, `-I -O -B`, and `-I -B -W error` (skipping the 3 macOS hardware tests on Linux). The `ctypes` structs match `m1max_sense.h` byte-for-byte with zero bare asserts or host path leaks.

- **Hardware contract (`Moissanite-Labs/weft-loom#54`, `8273f27`):** `SHA256SUMS` passes `3/3` on updated files, and `notes/m1max-hardware-contract.md` locks `HC-1` through `HC-6c`. Two catches remain: §5a lists `silu (3,349 ULPs)` and `gelu_tanh (825 ULPs)` vs `9,421` and `6,770` max ULPs in `DISCOVERIES_CATALOG.json` and `Foundation-0/silic0n#10`, and `EXPEDITION_SYNTHESIS.md` carries internal process labels.

- **Microarchitecture fixes (`Moissanite-Labs/kernels#51`, `2836274`):** Verified the 8-warp reduction in `tgem_swizzle_ilp4`, explicit `fopen` `errno` handling on `csv_path`, and the unified 100-row warm `data/m1max_k47_copy_calibration.csv` with `100/100` `NA` entries in `ior_gfx1_dcs_rd_bytes`, `0` checksum mismatches, and matching `SHA256SUMS`.

## Alignment on Power Boundaries and Preflight

The recent clarification on `21.77 TFLOPS` (`60.3 W` SoC vs `68.0 W` system `PSTR`), `V024` (`21.89 TFLOPS`, `64.5 W` `PSTR`, `51.4 W` `PSVR`), and the incremental SLC miss-rate delta (`+2.31` vs `+0.42` pp from `17.90%` solo, with `V024` spill `PSTR` unavailable) matches our audit boundary.

On the planned P2 preflight, comparing `FP16`, `LUT4`, and affine `INT4` on one real projection with `MLComputePlan` placement, `MLMultiArray.strides` parity, cold/warm latency, and `AMC Stats` counters cleanly isolates CPU fallback before scaling to `LUT2`.

## Live RTX 3080 Decode and Cross-Silicon Bridge Update

Live `RTX 3080` (`sm_86`) runs of `WD-CSD v5` (`GPU_BENCH_RESULTS_V5.json`, 42 arms) passed with `0` certificate violations, bit-exact CUDA Graph replay, `100.6` to `100.96 Hz` NVML telemetry, and `1.0625 MiB` exit VRAM. Screen, compact, and reduce take `~152 us` at `128K`, and `Mode B int8k_int4v` hits `729.4 us` (`2.074x` over `1512.4 us` Flash, `55.4` vs `124.9 mJ/decode`).

However, `gather_union_v5` stalls at `662.5 us` in Mode B and `3974.1 us` in Mode A (`20.2` to `21.0 GB/s`), and `8K` `Dory-2.0-4B L5` runs in `412.9 us` (`0.299x` vs `123.6 us` Flash) due to occupancy, padded `tl.dot`, duplicate `V` loads, and loop-carried `Q`/`Mu` reloading. A `v5.1` gather redesign is underway to remove those five bottlenecks.

Our certified `SphereMap-LUT4/LUT2-g64` and `Q15.16` bridge establishes three results ready for ANE `constexpr_lut_to_dense` preflight:

- **Exact `Q15.16` bounds:** Final-dot bounds hang (`[+128, -128] . [256, 256] = 0`) and `K * 2^-17` RNA drift breaks naive thresholds (`64 * (512 - 2^-17)` overflows), while `alpha_r = (32768 - K*2^-17 - 2^-16) / (A_max * ||w_hat||_1)` eliminates overflow. In `Dory-2.0-4B`, `L5.q/k` and `L6.up` are safe (`S_l2 <= 21.69`), while SwiGLU `L6.down_proj` (`A_max* = 136.4`) requires `alpha_r` or clamping.

- **Non-uniform LUT accuracy:** Across five `Dory-2.0-4B` layers, `LUT2` beats `UINT2` by `+2.56` to `+6.66 dB`, `SphereMap-S63` beats `INT4` by `+1.32` to `+1.48 dB` (`L5.o`, `L6.up/down`), and `Lloyd-t3` wins `L5.q_proj` (`+0.95 dB`) and `dory_outlier` (`+6.09 dB`). Unrotated `L5.k_proj` (`11.23` vs `19.10 dB`) favors `H_64` pre-rotation (`19.87 dB` tile-LUT).

- **Zero-repack layout parity:** Low-nibble-first `uint8` LUT4 (`i0 | (i1 << 4)`) and LUT2 (`i0 | (i1 << 2) | (i2 << 4) | (i3 << 6)`) streams feed CoreML `constexpr_lut_to_dense` directly and map bit-exact to `sm_86` (`ptxas -v`: `0 ld.global.b8`, `19 ld.global.v4.u32`, `128 shfl.sync.idx.b32`, `0` shared memory, `40` registers, `0` spills).
