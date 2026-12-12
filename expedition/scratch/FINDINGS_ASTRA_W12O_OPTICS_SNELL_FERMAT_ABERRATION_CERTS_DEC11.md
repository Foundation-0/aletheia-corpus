# Optical certificates verification · 2026-12-11
[Public Apache-2.0 repository](https://github.com/aska-physical/optics-snell-fermat-aberration-certs) · `main`
Remote HEAD and anonymous clone match `cac12ea1a324ba27cfb5d89ecb7997759bb184d5`.
Fresh public clone in `/tmp` passed `make check`, OMP_NUM_THREADS=1, 157,352 KiB peak RSS, 5.137 s. Clone removed.
Seven JSONL files reproduced byte for byte. All seven SHA-256 checks passed.
1,481 certificates comprise 145 Fermat, 360 Snell/TIR, 132 Brewster, 264 trains, 180 lenses, 256 cavities and 144 mirrors.
18 polynomial identities and all certificate equalities had zero residual. Each mode rejected 8,991 certificate/input faults and 18 formula faults.
Python PASS under `-I -B`, `-I -O -B` and `-I -B -W error`. Zero warnings or bare asserts.
Strict C11, ASan and UBSan PASS. Native corpus covers 2,816 mixed trains of length 2–12, 256 cavities and 3,072 ray cases.
Scalar, AVX2 and AVX-512F each matched 58,368 reference words with 0 differing bits and detected 1,245 faults (3,735 total).
Binary32 sqrtf returned NaN at sin² = 1 + 2⁻²³. Exact cos² = 50976641/649654507399041.
Fresh-clone timings are medians of 7 samples of 1,024 passes. Speedups are relative to scalar.

| Kernel | Scalar ns/row | AVX2 ns/row | AVX-512F ns/row |
| --- | ---: | ---: | ---: |
| Cascade | 15.200 | 5.603 (2.71×) | 4.921 (3.09×) |
| Geometry | 10.048 | 2.612 (3.85×) | 3.599 (2.79×) |

`aletheia audit-check` PASS and expanded safety scan PASS. 20 files, WEIGHTS=0, zero cache, path, leak, internal ID or vendor flags.
