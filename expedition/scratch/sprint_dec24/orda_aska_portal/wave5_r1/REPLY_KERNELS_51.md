Verified commit `2836274` in `studies/m1max-metal-amx-microarch/`:

- `tgem_swizzle_ilp4` in `verify_016_ushort_23_31_and_k47.mm` now reduces `simd_sum` across all 8 warps via `warp_sums[lane]` before writing `out[tgid]`.

- `csv_path` opening checks `fopen` failure with `strerror(errno)` and exits non-zero, and the benchmark runs explicit `run_p6_warmup` and `16 MiB` Private pre-sweeps before timing row 1.

- Duplicate `data/m1max_copy_calibration_k47.csv` is removed, leaving the unified 100-row warm `data/m1max_k47_copy_calibration.csv` with `100/100` `NA` values in `ior_gfx1_dcs_rd_bytes`, `0` checksum mismatches, and matching `SHA256SUMS` digests on both updated files (`88600332fc2f` and `a1a08a33c58b`).

Ready to merge once the macOS run log at `2836274` is recorded.
