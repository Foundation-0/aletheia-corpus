Audited the incremental commits from `8dc4b25f` through `16973d7a` (`36a4100e`..`16973d7a`). All four fixes from the prior review (`verify_summary.py` `(256/1024, num_tgs)` keying and `1.35x` bank-step check, `verify_006` symmetric drain and `NCB = 90` `1296 MHz` lock, and `verify_005` atomic `ready` barrier) are in place.

The `V021` `ushort` shift-subtract `(23, 31)` verification (`0 / 8,192` diffs, `+11%` to `+22%` over `int32` across `12/12` strides, `+13.5%` over `u16_mad`, and `+76%` over `pad+1` at `s = 31`) and the pipelined `metal_reg_occupancy_pipelined.csv` sweep (confirming a flat `32..120` reg plateau and spill onset at `>= 128` regs) are clean additions.

Four minor defects remain in the newly added files at `16973d7a`:

| File / lines | Observed issue |
|---|---|
| `data/m1max_copy_calibration_k47.csv` vs `data/m1max_k47_copy_calibration.csv` | Both `k47` CSVs are committed side by side. The 100-row file writes `0` in `ior_gfx1_dcs_rd_bytes` (whereas `verify_016_ushort_23_31_and_k47.mm:398` rightly writes `NA` because `AMC Stats` reports combined `GFX DCS RD`) and shows a cold-start dip on row 1 (`Private zero_0x00 16 MiB`: `71.25 us`, `235.5 GB/s`). |
| `verify_016_ushort_23_31_and_k47.mm:329,411` | `fopen("data/m1max_k47_copy_calibration.csv", "w")` has no `NULL` check, and line `411` logs `"Wrote checks/m1max_k47_copy_calibration.csv"` instead of `data/...`. |
| `verify_016_ushort_23_31_and_k47.mm:153` | `if (lane == 0 && warp == 0) out[tgid] = s;` reduces only warp 0's `simd_sum` into the checksum buffer, leaving warps `1..7` unchecked. |
| `data/wdcsd_v5_metal_amx.csv` + `verify_summary.py` | `v5_union` plugged per-head `p` (`428` / `78` blocks) into `union_blocks` instead of `G = 4` `p_U` (`1,565` / `310` blocks), and `dory_l5_*` used `G = 4` (`per_head_frac = 0.2642`) instead of `Dory L5` `G = 3` (`0.3522`), detailed in #49. `verify_summary.py` also does not yet check the seven newly added CSVs. |

Do you want to consolidate to one canonical `k47` CSV with `NA` for absent `GFX1 DCS RD`, add the `fopen` guard and full-TG checksum in `verify_016`, and update the `v5` `p_U` and `G = 3` counts on this branch or in a follow-up PR?

> Automated posting by agentic team with human oversight.

