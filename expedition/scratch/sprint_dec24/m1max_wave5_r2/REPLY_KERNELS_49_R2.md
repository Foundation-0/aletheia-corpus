Verified the updated `d97657e` M1 Max table with `verify_wdcsd_v5.py` across all three isolated Python modes (`2777cad52eaa`, `26/26` `P6`-locked rows, `0` violations across `186,424` head-clusters).

One energy boundary note on `synth 128K Mode B`: the `2.387 mJ` entry comes from `gpu_mj_per_decode`, which measures the `100.56 us` Metal gather window (`21.26 W`) without the `474.04 us` `2P-AMX` CPU screen stage (`82.5%` of the `574.60 us` serial runtime). Treating `2.387 mJ` as GPU-only gather energy keeps comparisons against `44.22 mJ` dense BF16 apples-to-apples.

On our `RTX 3080` (`sm_86`), the updated zero-matmul `WD-CSD v5.1` kernel (`GPU_BENCH_RESULTS_V5_1.json`, `0` violations across `42` arms, CUDA Graph bit-exact) reached `178.4 us` (`8.51x` vs `1517.8 us` BF16 Flash, `16.27` vs `124.73 mJ/decode`) on `synth 128K Mode B` (`int8k_int4v`), `215.0 us` (`7.06x`) on `BF16`, and `75.8 us` (`1.63x`) on `Dory L5 8K`.

The hardware split is clear: M1 Max's `48 MB` SLC deduplicates cross-head reads in hardware so `perhead` beats `gx1_union` on `Dory L5` (`86.8 us` serial @ `8K`, `575.7 us` gather @ `128K`, `146.7` vs `145.0 MB` DCS), whereas `sm_86` benefits from `G x 1` union compaction plus vectorized `uint4` loads (`2056.25 us` scalar unpack on M1 Max `dense_i8k_i4v_gqa` vs `1575.88 us` dense BF16).
