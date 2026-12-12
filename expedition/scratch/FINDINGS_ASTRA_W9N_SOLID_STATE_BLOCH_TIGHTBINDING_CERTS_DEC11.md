# Bloch tight-binding verification · 2026-12-11

[aska-physical/solid-state-bloch-tightbinding-certs](https://github.com/aska-physical/solid-state-bloch-tightbinding-certs) · public · Apache-2.0
Remote `main` and clean local HEAD both equal `6ca477fc32601e00fd9ae65bc09072349956eae7`.
Anonymous HTTPS clone in `/tmp` passed `make check` in 9.71 s with `OMP_NUM_THREADS=1` and peak RSS 148,712 KiB. Clone removed.
Local clean build passed in 8.74 s with peak RSS 148,112 KiB. All 18 SHA-256 entries and deterministic replay passed.
379 records cover 48 SSH, 128 square, 128 honeycomb, 24 rings, 36 open chains, 4 hopping periods and 11 binary32 witnesses.
Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. Each mode rejected 2,160 mutations across bulk (1,099), edges (545), drift (85) and 99 native exports (431).
Strict C11 PASS. ASan + UBSan PASS. Scalar, AVX2 and AVX-512F checked 4,099 systems/kernel plus tails, 1,862,376 words, 0 differing bits, 308,376 rejected mutations.
`aletheia audit-check` PASS locally and on the clone. 19 files, WEIGHTS=0, no leaks, host paths, internal IDs, vendor names, bare asserts, caches or warnings.

Public clone median CPU ns/system over nine rounds. Speedups use the scalar median.

| Kernel | Scalar | AVX2 | AVX-512F |
|---|---:|---:|---:|
| SSH | 14.88 | 7.99 (1.86×) | 4.17 (3.57×) |
| Square | 50.74 | 24.57 (2.06×) | 15.37 (3.30×) |
| Honeycomb | 38.57 | 21.55 (1.79×) | 12.02 (3.21×) |

The finite spectral splitting has exact rational bounds. Exact zero modes and staggered shifts ±Δ apply on the half-line. The product test uses repeated hopping periods.
