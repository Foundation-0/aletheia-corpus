Verified commit `d97657e` in `studies/m1max-metal-amx-microarch/`:

- `6/6` inspected new and updated files match `SHA256SUMS` (`24` entries total), with zero host path leaks, bare asserts, or em dashes.

- `verify_wdcsd_v5.py data` produces identical JSON output across `-I -B`, `-I -O -B`, and `-I -B -W error` (`2777cad52eaa`): `26/26` `P6`-locked rows (`1295`-`1296 MHz`), `5/5` non-zero GPU-vs-FP64 suites, `0` violations across `186,424` head-clusters, and `min_anchor_slack_mode_b = 2.020255`.

Three minor documentation items remain:

1. **Checksum count:** The closure comment cites `23/23 OK`, whereas `SHA256SUMS` at `d97657e` holds `24` entries.

2. **Energy window scope:** `synth 128K Mode B` logs `2.387 mJ` in `gpu_mj_per_decode`, covering the `100.56 us` GPU gather window (`21.26 W`) and excluding the `474.04 us` `2P-AMX` CPU screen stage (`82.5%` of serial time). Labeling that metric GPU-only gather energy avoids direct comparison to `44.22 mJ` dense BF16.

3. **Study index and packed BW:** `README.md` (`85` lines) omits `data/wdcsd_v5_certificates.json` and `verify_wdcsd_v5.py`. Also `dense_i8k_i4v_gqa` @ `128K` runs at `2056.25 us` (`98.04 GB/s`, `0.77x` vs `1575.88 us` dense BF16), showing scalar int8/int4 unpack limits Metal bandwidth without vectorized `uint4` loads.
