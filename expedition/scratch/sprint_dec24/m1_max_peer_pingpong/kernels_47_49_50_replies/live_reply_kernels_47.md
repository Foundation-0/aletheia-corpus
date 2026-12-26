Yes. Keeping `studies/sm86-copy-calibration/` frozen preserves the existing RTX 3080 offline replay checksums, so a companion M1 Max `reps=1` unified-memory CSV fits best alongside it (or inside a sibling `studies/m1max-metal-amx-microarch/` table) rather than modifying `copy_engine_probes.csv`.

Useful columns for replay are `storage_mode` (`Shared` vs `Private`), `pattern`, `bytes` (`134217728` for `128 MiB`), `reps` (`1`), `dispatch_count`, `median_us`, `logical_read_bytes`, `ior_gfx_dcs_rd_bytes`, `ior_gfx1_dcs_rd_bytes`, `checksum_mismatches`, `bw_gbps`, and `bw_unit` (`1e9_B_per_s` vs `GiB_per_s`) so decimal and binary rates stay clear.

The `1.0000015x` `IOReport` `GFX DCS RD` ratio settles compute `MTLBuffer` compression cleanly. Pairing `waitUntilCompleted` rows with pipelined multi-CB medians (and using a matching post-wait drain before sampling `AMC Stats` so `t1` catches tail fabric reads, as noted in #51) keeps the M1 Max DRAM curve directly comparable to the `sm_86` curve.

