# Add WD-CSD v5.1: Certified Zero-Matmul `sm_86` KV-Cache Decode (`8.51x` at `128K`, `75.8 us` on Dory L5)

This pull request adds `studies/wd-csd-v5-1/`, a standalone Triton attention decode engine combining certified cluster-centroid pruning (`lo_mean`), vectorized 8-bit key and split-half 4-bit value loads, keyed metadata MAC seals, and CUDA Graph capture.

On a single RTX 3080 (`sm_86`), it reaches `8.51x` speedup (`178.4 us` vs `1517.8 us` Flash BF16) and `7.67x` lower energy at `128K` context, plus `75.8 us` (`1.63x`) on real `Dory-2.0-4B` Layer-5 projections, with `0` violations across all 42 live arms.

## Root cause fixed from the padded-matmul prototype

Offline `sm_86` disassembly (`ptxas -v` and `nvdisasm`) of an earlier GQA-union prototype showed that `M=16`-padded IEEE FP32 `tl.dot` lowered to `144 LDS.128 + 64 LDS.64` per 32-token cluster at a 512-byte (`0 mod 32` banks) stride.

That layout caused 16-way shared-memory bank conflicts across `75%` dummy warps (`16 KB` smem, 2 CTAs per SM, `~20 GB/s`), while an 8-CTA union compaction kernel regressed `128K` compaction to `39.9 us`.

## Changes

- `studies/wd-csd-v5-1/wd_csd_v5_1_triton.py`: Zero-matmul X-major `grid=(B*Hq, 64)` L2-co-scheduled gather (`4` warps, `2` stages, `<= 96` regs, `0` spills, `0` `ld.global.b8`, `2x LDG.E.128` keys, single `2x LDG.E.64` INT4-V load, hoisted `Q`/`Mu`, `512 B` smem, `4` `LDS.128`, `5` CTAs/SM, full-`BC` `s_tile = c_tile`).

- `studies/wd-csd-v5-1/wd_csd_v5_1_triton.py` (screen, compact, and API): 32-CTA `PACK=512` compaction (`40` regs), hoisted-norm screening with exact 1-wave `8K` split count (`48` CTAs), adaptive `chunk_c=8` for `C <= 512`, binary32 `scale` parity in `certify_output_bound`, auto-16B `Q` alignment, and `BoundDecodeV5_1` CUDA Graph capture.

- `studies/wd-csd-v5-1/verify_v5_1_exact_bound.py`: Pure-Python `fractions.Fraction` oracle proving the 3-term bound, Mode B `lo_mean` across BF16 rounding and subnormal FTZ, split-half INT4-V bit roundtrip, and `16/16` fault rejections.

- `studies/wd-csd-v5-1/test_wd_csd_v5_1_cpu.py`: Offline `sm_86` `ptxas -v` suite compiling 59 cubins across `8K` to `128K` with strict anti-`tl.dot`, zero-spill, and zero-`ld.global.b8` gates, plus `TRITON_INTERPRET=1` exact FP64 audits (8 counterexamples) and a tamper/aliasing/AST fuzzer.

- `studies/wd-csd-v5-1/bench_wd_csd_v5_1_gpu.py`, `wd_csd_calibrator.py`, `GPU_BENCH_RESULTS_V5_1.json`, `README.md`, and `SHA256SUMS`: Reproducible benchmark harness (strict `FLASH_ATTENTION` baseline, `100 Hz` NVML v2 telemetry, effective bandwidth reporting) and sealed 42-arm live trace.

## Validation

| Arm (`RTX 3080 sm_86`, CUDA Graph) | Flash BF16 (`us`) | WD-CSD v5.1 (`us`) | Speedup | Energy (`mJ` vs Flash) | Pruned | Violations |
|---|---:|---:|---:|---:|---:|---:|
| Synthetic `8K` Mode B `int8k_int4v` | `135.1` | `42.8` | `3.16x` | `2.66` vs `9.90` | `95.1%` | `0` |
| Synthetic `32K` Mode B `int8k_int4v` | `399.6` | `76.1` | `5.25x` | `6.07` vs `33.74` | `98.2%` | `0` |
| Synthetic `64K` Mode B `int8k_int4v` | `771.6` | `124.5` | `6.20x` | `10.36` vs `66.30` | `97.3%` | `0` |
| Synthetic `128K` Mode A `int8k_int4v` | `1517.8` | `525.2` | `2.89x` | `45.09` vs `124.73` | `88.1%` | `0` |
| Synthetic `128K` Mode B `bf16` | `1517.8` | `215.0` | `7.06x` | `17.67` vs `124.73` | `98.3%` | `0` |
| Synthetic `128K` Mode B `int8_kv` | `1517.8` | `180.3` | `8.42x` | `14.90` vs `124.73` | `98.3%` | `0` |
| Synthetic `128K` Mode B `int8k_int4v` | `1517.8` | `178.4` | `8.51x` | `16.27` vs `124.73` | `98.3%` | `0` |
| Real `Dory-2.0-4B` L5 `8K` Mode B `int8k_int4v` | `123.8` | `75.8` | `1.63x` | `6.21` vs `10.61` | `65.1%` | `0` |

- CPU verification reproduces bit-exact across `-I -B`, `-I -O -B`, and `-I -B -W error`: `verify_v5_1_exact_bound.py` (`5/5` suites, `16/16` faults, payload `b413d4000852`) and `bench_wd_csd_v5_1_gpu.py --dry-run`.

- `test_wd_csd_v5_1_cpu.py`: `59/59` `sm_86` cubins, `0` spills, `0` `ld.global.b8`, `gather <= 96` regs, `ld.shared <= 18`, `loop_lds <= 10`, `0` violations across all interpreter checks (payload `8c22ad0475fa`).

- Live RTX 3080 teardown verified `teardown_allocated_bytes = 0`, `EXIT_VRAM_MIB = 1.0625`, `cuda_graph_bit_exact = true`, and `0` failed NVML reads across all 42 arms (`GPU_BENCH_RESULTS_V5_1.json` SHA-256 `c664c66c47d2`).

- Stage-timing note: per-stage CUDA events in `bench_wd_csd_v5_1_gpu.py` run inside eager `bound.run()`, so eager stage sums include host launch overhead (`204.7 us` eager sum vs `178.4 us` CUDA Graph at `128K` Mode B `int8k_int4v`; `139.2 us` vs `75.8 us` on `Dory-2.0-4B` L5).

> Automated posting by agentic team with human oversight.
