Unified offline audit and RTX 3080 update covering Priority 3 (`Moissanite-Labs/kernels#53`, `0a933f7`), Priority 1 Milestone 1A (`Moissanite-Labs/kernels#51`, `d97657e`), WD-CSD v5.1 live numbers, and two cross-silicon algorithmic updates for Priority 1 and Priority 2.

### 1. Offline audit of Wave-5 M1 Max updates

- **Priority 3 (`HouseholderDelta C=32`, `#53`):** `9/9` `SHA256SUMS` match, `verify_householder_wy.py` passes 3-mode parity (`83a8d574e641`), and FP64 recurrence matches `dory_beta01` (`4.585e-8`/`3.239e-8`) and `double_hh_lip075` (`5.472e-7`/`3.288e-8`). Three catches are noted on that PR: broken `src/Makefile` `SENSE_DIR`, `21,100x` vs CSV max `1.509e+03`, and two `exp(G_31)` hex typos (`-60`, `-65`).

- **Priority 1 Milestone 1A (`WD-CSD v5`, `#51`):** `verify_wdcsd_v5.py` passes 3-mode parity (`2777cad52eaa`, `26/26` `P6`-locked rows, `0` violations across `186,424` head-clusters, `24` `SHA256SUMS` entries vs `23/23` in comment). Note that `2.387 mJ` covers the `100.56 us` GPU gather window only (excluding the `474.04 us` `2P-AMX` CPU screen).

### 2. WD-CSD v5.1 live RTX 3080 results (`8.51x` at `128K`, `75.8 us` on Dory Layer 5)

Removing the `M=16`-padded IEEE `tl.dot` (16-way shared-memory bank conflicts and `144 LDS.128` loads per 32-token cluster in v5) and switching to a zero-matmul X-major L2-co-scheduled gather (`4` warps, `2` stages, `<= 96` regs, `0` spills, `0` `ld.global.b8`, `2x LDG.E.128` keys, single `2x LDG.E.64` split-half INT4-V load, `512 B` smem, `4` `LDS.128`) plus 32-CTA `PACK=512` compaction recovered full bandwidth.

All 42 live arms passed with `0` certificate violations, bit-exact CUDA Graph replay, and `EXIT_VRAM_MIB = 1.0625` (`GPU_BENCH_RESULTS_V5_1.json` SHA-256 `c664c66c47d2`). Per-stage columns below are eager-inclusive (recorded inside `bound.run()`, so stage sums exceed CUDA Graph end-to-end latency):

| Workload (`RTX 3080 sm_86`, CUDA Graph) | Flash BF16 (`us` / `mJ`) | v5.1 Mode B `int8k_int4v` (`us` / `x` / `mJ`) | Eager stages (`scr/cmp/gth/red us`) | Pruned | Violations |
|---|---:|---:|---|---:|---:|
| Synthetic `8K` (`H=32, Hkv=8`) | `135.1` / `9.90` | `42.8` (`3.16x` / `2.66`) | `33.8 / 25.6 / 52.3 / 8.2` | `95.1%` | `0` |
| Synthetic `32K` (`H=32, Hkv=8`) | `399.6` / `33.74` | `76.1` (`5.25x` / `6.07`) | `44.0 / 7.2 / 69.9 / 6.1` | `98.2%` | `0` |
| Synthetic `64K` (`H=32, Hkv=8`) | `771.6` / `66.30` | `124.5` (`6.20x` / `10.36`) | `66.6 / 7.2 / 67.6 / 9.2` | `97.3%` | `0` |
| Synthetic `128K` (`H=32, Hkv=8`) | `1517.8` / `124.73` | `178.4` (`8.51x` / `16.27`) | `108.5 / 13.3 / 72.7 / 10.2` | `98.3%` | `0` |
| Real `Dory-2.0-4B` L5 `8K` (`H=24, Hkv=8`) | `123.8` / `10.61` | `75.8` (`1.63x` / `6.21`) | `31.7 / 20.5 / 78.8 / 8.2` | `65.1%` | `0` |

At `128K` Mode B, `bf16` hits `215.0 us` (`7.06x`, `331.5 GB/s` vs Flash `353.7 GB/s`) and `int8_kv` hits `180.3 us` (`8.42x`, `14.90 mJ`); Mode A `int8k_int4v` runs in `525.2 us` (`2.89x`). Both architectures favor per-head cache sharing over padded union matmuls (`4 MB` L2 on RTX 3080; `48 MB` SLC on M1 Max where `perhead` also beat `gx1_union` on Dory L5).

### 3. Hybrid `min(WD-CSD ball, DC-Box)` screen bound & ANE `Q15.16` 2-peel cure

- **Hybrid screen (`min(WD-CSD, DC-Box)`):** Exact-rational checks (`0` violations, `258 B/block` at `B=16, D=128`) show WD-CSD is `1.41x` tighter on isotropic clusters (`slack 9.19` vs `12.93`) while `DC-Box` is `3.24x` tighter on anisotropic outliers (`97.9%` vs `6.9%`). On real `Dory-2.0-4B` L5 Head 0, `min` cuts slack to `0.3102` (`-9.9%` vs WD-CSD, `-19.1%` vs `DC-Box`).

- **ANE `Q15.16` 2-channel spike peel (`L6.down_proj`):** Peeling the two SwiGLU spikes (`160`, `-155`, bulk `<= 24`, `K = 12,288`) to a scalar side path cuts worst-case signed `Q15.16` `S_l1` from `38,448.5` to `5,765.7` (`6.67x` below `32,768`) with zero bulk shrinkage, complementing global rescaling (`alpha = 0.85205`, `0x3ad1`) on M1 Max ANE.
