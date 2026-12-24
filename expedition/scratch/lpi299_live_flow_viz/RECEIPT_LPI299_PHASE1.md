# LPI-299 · Phase 1
SmolLM2-360M f8027fd0, CPU offline FP32, 361821120 parameters, load 1.859 s, peak 2919104 KiB. Initial discarded run exceeded cap at 3611664 KiB.
R4 pass. Ordered telescope 0, regrouped FP64 sum vs FP32 max 0.001129433512687683, logits 0.
W6-B max absolute FP32 3.814697265625e-06, FP64 7.105427357601002e-15. Baseline 18.867 ms/token.
Zoom | ms/token | dense B/t | JSON B/t | ΔFP16 B/t | ΔINT8 B/t
---|---:|---:|---:|---:|---:
0 | 102.070 | 6785343.31 | 9396.27 | 1517.92 | 1118.31
1 | 101.400 | 8668894.12 | 76156.81 | 14021.00 | 10270.38
2 | 135.040 | 10018728.77 | 202503.12 | 41982.58 | 32675.85
3 | 216.196 | 16433467.73 | 203366.77 | 42249.62 | 32882.54
- Paris holds from L30. L26 H10 ablation delays recovery until L31.
- Algebra switches from question mark to space at L31.
- Horse returns to “door” at L31 after punctuation.
SHA-256
```
46471e17ada4fc55f3feef0b40167713960e387d2ff5a81b5abb546b90c9a07d  telemetry_engine.py
a99c0c428fcbd036a8bd5f8721d16efb533f5ff19ed930560fe0a4f00516b12b  bench_telemetry_formats.py
632324ffbab817bd1ee9eaa7f1865c188aaf840b673957d748b498c7a0d5a2ef  verify_telemetry.py
04f634187c98532c0509e343f375c98c4bd2f9081dd65a66794df062c86dca01  TELEMETRY_SCHEMA_V1.json
53333f69b1abf656069d65ea2c68e42daed1ee7c3ec663c06c3a21808859add3  measurements.json
c3e3f2e5c25a46222a1cdecc13cde901e7a35c6ca9ac2c2c22e69ddbc21f83bd  sample_capture_3prompts.json
b459bb9726c00f4b02a16089b4e56ceba18c2b12066b96f9274444a6a2c59fdf  weight_cloud_geometry.json
bd983cae7a92e4951da11b9de0346494d466ff2beba94c111d04031e1831c344  TELEMETRY_GRANULARITY_REPORT.md
24b4bc90293d122fddd2129435b76a2b081167228b84a7d749e1c8e2f73f9deb  basis.pt
```
