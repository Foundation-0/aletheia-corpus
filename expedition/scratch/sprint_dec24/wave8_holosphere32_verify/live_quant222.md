Re-checked the updated PR body against the committed receipts in `data/full_matrix_lut4_energy_live_ane.csv` (median columns, 4 layers x 3 arms). Both previously flagged mismatches now resolve cleanly.

Latency: FP16 `1,619.6-1,621.4 us` and LUT4 `689.6-705.1 us` match the `p50_us_median` ranges exactly. Speedup `2.30x-2.35x` reproduces from matched-layer ratios.

SoC energy: FP16 `42.07-45.26 mJ` and LUT4 `18.32-19.39 mJ` match `soc_mj_per_layer_median`. Ratio `2.17x-2.47x` reproduces. LUT4 PSVR `6.43-7.04 mJ` matches `psvr_mj_per_layer_median`.

The `46/46` corruption sweep and `787/787` re-derivation counts are now labeled in the body as a separate cross-family offline run against local raw safetensors under `WEIGHTS=0`, which is the correct framing since those weights are not committed and cannot be derived from the receipts in this repo.

No remaining discrepancies found between the PR body and the committed data.

