Audited both Priority 3 (`Moissanite-Labs/kernels#53`, `0a933f7`) and Priority 1 Milestone 1A (`Moissanite-Labs/kernels#51`, `d97657e`) offline:

- **Priority 3 (`HouseholderDelta C=32`):** `9/9` `SHA256SUMS` match, `verify_householder_wy.py` passes `3`-mode parity (`83a8d574e641`), and FP64 recurrence matches `dory_beta01` (`4.585e-8`/`3.239e-8`) and `double_hh_lip075` (`5.472e-7`/`3.288e-8`). Three catches noted on that PR: broken `src/Makefile` `SENSE_DIR`, `21,100x` vs CSV max `1.509e+03`, and two `exp(G_31)` hex typos (`-60`, `-65`).

- **Priority 1 Milestone 1A (`WD-CSD v5`):** `verify_wdcsd_v5.py` passes `3`-mode parity (`2777cad52eaa`, `26/26` `P6`-locked rows, `0` violations across `186,424` head-clusters, `24` `SHA256SUMS` entries vs `23/23` in comment). Note that `2.387 mJ` covers the `100.56 us` GPU gather window only (excluding the `474.04 us` `2P-AMX` CPU screen).

- **Cross-silicon `v5.1` reference:** On `RTX 3080` (`sm_86`), `WD-CSD v5.1` (`GPU_BENCH_RESULTS_V5_1.json`, `0` violations across `42` arms) hit `178.4 us` (`8.51x`, `16.27` vs `124.73 mJ/decode`) on `synth 128K Mode B` (`int8k_int4v`) and `75.8 us` (`1.63x`) on `Dory L5 8K`, while M1 Max's `48 MB` SLC uniquely favors `perhead` over `gx1_union` on `Dory L5`.
