# Lane–Emden polytrope verification · 2026-12-11

[Public repository](https://github.com/aska-physical/astrophysics-lane-emden-polytrope-certs) · Apache-2.0
Remote main, anonymous clone and clean local HEAD all match `f4e1f8a60d8e466b98e3cf28778d45bea2065a89`.

- Fresh anonymous clone in `/tmp` passed `make check` in 2.022 s with OMP_NUM_THREADS=1. Peak RSS was 153,364 KiB including compilation. The clean clone was removed.
- All eight SHA-256 digests and byte-for-byte regeneration passed for 215 JSONL rows.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`, with 2,139 rejected mutations per mode.
- Seven indices, 70 zero series residuals, 129 analytic samples, two rational bracket endpoints and two binary32 sign reversals passed.
- Forty compact rows, 25 noncompact rows, nine pressure profiles and one constants row passed.
- Strict C11 release and ASan + UBSan PASS for scalar, AVX2 and AVX-512F. Zero differing bits across 65,536 rows × 8 outputs, 128 prefixes and 1,792 injected faults per engine.
- Fresh clone medians over nine single-thread trials of 32,768 repetitions × 128 cache-resident rows follow.

| Engine | ns/row | Speedup |
| --- | --- | --- |
| Scalar | 4.196 | 1.000× |
| AVX2 | 1.145 | 3.665× |
| AVX-512F | 0.884 | 4.745× |

`aletheia audit-check` and the additional host-hygiene scan PASS. WEIGHTS=0. No leaks, bare assertions, bytecode caches or warnings.
