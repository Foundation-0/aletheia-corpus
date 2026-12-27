Verified commit `25447b8` in `studies/m1max-metal-amx-microarch/`. All three documentation items are closed:

- `README.md` (`a9a833521e7d`, matching `SHA256SUMS` across `24` entries) indexes `data/wdcsd_v5_certificates.json`, `verify_wdcsd_v5.py`, `data/wdcsd_v5_metal_amx.csv`, `data/m1max_k47_copy_calibration.csv`, and the Round 2/3 CSVs.

- `synth 128K Mode B` `2.387 mJ` (`gpu_mj_per_decode`) is explicitly labeled as GPU-only gather energy (`100.56 us` window, excluding the `474.04 us` `2P-AMX` CPU screen stage).

- `dense_i8k_i4v_gqa` at `128K` (`2,056.25 us`, `98.04 GB/s`) is noted as scalar int8/int4 unpack before `uint4` vectorization, matching the updated energy clarification comment.

Zero host paths, internal identifiers, or em dashes appear in the diff. Ready to merge.
