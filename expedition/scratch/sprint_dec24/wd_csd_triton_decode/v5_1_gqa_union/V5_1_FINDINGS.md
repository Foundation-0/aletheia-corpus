# WD-CSD v5.1 Findings — Live RTX 3080 Breakthrough (`8.51x @ 128K`, `75.8 us` Dory L5, `0` Violations)

- **Live RTX 3080 (`sm_86`, 48 SMs, 384 GB/s) Breakthrough (`GPU_BENCH_RESULTS_V5_1.json`, `42/42` arms, `0` violations, `cuda_graph_bit_exact=true`, `teardown_allocated_bytes=0`, `EXIT_VRAM_MIB=1.0625`, `100 Hz` NVML `0` failed reads):**
  - **`128K` Mode B `int8k_int4v`:** **`178.4 us` (`8.510x` vs Flash `1517.8 us`)**, `16.27 mJ` (`7.67x` less energy vs `124.73 mJ`), `98.3%` pruned, eager-inclusive stage split `scr/cmp/gth/red = 108.5 / 13.3 / 72.7 / 10.2 us` (`4.09x` faster than `v5` `729.4 us`, `9.11x` faster gather).
  - **Stage-Timing Note:** `bench_wd_csd_v5_1_gpu.py:634-642` records stage CUDA events inside eager `bound.run()` (embedding host launch gaps, so eager stage sums exceed CUDA-graph end-to-end: `204.7 > 178.4 us` at `128K-B`, `139.2 > 75.8 us` on `Dory L5`).
  - **`128K` Mode B `int8_kv` / `bf16`:** `180.3 us` (**`8.417x`**, `14.90 mJ` = `8.37x` less energy) / `215.0 us` (**`7.059x`**, `331.5 GB/s` gather BW = `93.7%` of Flash `353.7 GB/s`).
  - **`128K` Mode A `int8k_int4v`:** **`525.2 us` (`2.890x` vs Flash)**, `7.81x` faster than `v5` (`4103.1 us`) and faster than `v3` (`542.4 us`); `64K` Mode A `bf16` hit **`351.3 GB/s`** (exceeding Flash `347.9 GB/s`).
  - **`64K / 32K / 16K / 8K` Mode B `int8k_int4v`:** `124.5 us` (**`6.197x`**) / `76.1 us` (**`5.253x`**) / `56.7 us` (**`3.695x`**) / `42.8 us` (**`3.156x`** vs Flash `135.1 us`, `2.66 mJ` vs `9.90 mJ`).
  - **Real `Dory-2.0-4B-BF16` L5 NoPE (`8K`, `G=3`):** **`75.8 us` (`1.634x` vs Flash `123.8 us`)**, `6.21 mJ` vs `10.61 mJ`, **`5.45x` faster than `v5` (`412.9 us`) and `17.0 us` faster than `v3` (`92.8 us`)**, `0` violations.
- **Root Cause Fixed (`../SOP27_WHY_PEEL_WD_CSD_V5.md` & `V5_LIVE_GPU_POSTMORTEM_WHY_PEEL.md`):** `v5` `M=16` IEEE matmul emitted `144 LDS.128 + 64 LDS.64`/cluster with `512 B` (`0 mod 32`) 16-way SMEM bank conflicts (`75%-81%` dummy warps, `16 KB` smem, `2 CTAs/SM` -> `20 GB/s`); `compact_union_v5` ran only `8` CTAs (`39.9 us`).
- **v5.1 Engine (`wd_csd_v5_1_triton.py`, `0` bare asserts, `0` host syncs/scalar reads, `0` padded matmuls):**
  1. Zero-matmul X-major `grid=(B*Hq, 64)` L2-co-scheduled gather (`4w/2stg`, `<=96r`, `0` spills, `0` `ld.global.b8`, `2x LDG.E.128 K + 2x LDG.E.64` 1x-V, hoisted `Q`/`Mu`, `512 B` smem, `4 LDS.128`, `12` loop `BAR`, `5 CTAs/SM`, full-`BC` `s_tile=c_tile`).
  2. Parallel `32`-CTA `compact_v5_1` (`PACK=512` for `C>=512`, `40r`, `13.3 us` @ `128K`), hoisted `screen_split_v5_1` (`0` loop `sqrt`, `8K` `S_SCR=6` = `1.00` wave), adaptive `chunk_c=8` for `C<=512`, and all 6 R1 minor notes resolved.
- **CPU Verification (`3x R4` bit-exact):**
  - `verify_v5_1_exact_bound.py`: `5/5` suites, `8/8` CE, `16/16` faults, R4 `cae8eff604f9`, `PAYLOAD_SHA256=b413d4000852575ded81c6149fce1d018bfb6122a814e34f941c5059fd9a2d25`.
  - `test_wd_csd_v5_1_cpu.py`: **59/59 `sm_86` cubins** (all 5 `N`), `0` spills/`b8`, gather `<=96r`/`2-10x LDG.E.128`/`ld.s<=18`/`loop_lds<=10`, `0` viol `CE1-CE8` A+B + `N=257` + `G=3/8` + anti-dot AST/fuzzer; R4 `cef4f60f6ef7`, `PAYLOAD_SHA256=8c22ad0475fa82c9cb32f5ef6e80c7d7b8e6416a6f2927bab6f23fe161201975`.
  - `bench_wd_csd_v5_1_gpu.py --dry-run`: R4 `f857ae2c1d61`; `v5_gqa_union/SHA256SUMS` `6/6 OK` (`a09bbfeefa4e`) untouched; `../BLINDED_V5_R1_PASS_REPORT.md` verbatim (`ffc8d6c6a456`).
