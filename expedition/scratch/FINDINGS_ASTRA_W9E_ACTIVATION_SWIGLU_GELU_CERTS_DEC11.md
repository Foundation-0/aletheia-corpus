# Gated MLP verification • 2026-12-11
[Public repository](https://github.com/Moissanite-Labs/activation-swiglu-gelu-certs) • Apache-2.0 • main
Remote commit `60781e584e2bea37f512270c302a70357fe9dc31` matches the clean local tree and anonymous clone.
Local and fresh public clone `make check` PASS with OMP_NUM_THREADS=1. Clone peak RSS 138,680 KiB. Temporary clone removed.
4 reproducible JSONL files, SHA256SUMS 4/4 PASS, 190 records (72 width, 24 network, 76 activation, 18 precision).
21 standard dimensions and 3 tie cases across 64/128/256 alignment. FLOPs count matrix projections only.
Exact gauge and permutation residuals 0. Verified 262 gradient entries, 22 JVP entries and 8 smooth gate obstructions.
HardSwish minimum −3/8 at −3/2. Rational sigmoid proxy infimum −1/2 is unattained. Retained Adam state can revive a unit.
64,384 rounding midpoints PASS. FP16 at 260 produces NaN then 16896 after balancing. BF16 overflows at the 2^64 witness.
6 INT8 cases reduce up-projection squared error by >256× or to zero. 3 native batches checked over rationals.
Python `-I -B`, `-I -O -B`, `-I -B -W error` PASS with identical stdout. 2,030/2,030 mutations rejected per mode.
Strict C11, scalar, AVX2, AVX-512F, ASan + UBSan PASS. 75 cases, 740,628 int64 comparisons, 0 differing bits, 715/715 faults rejected.
Fresh clone forward medians in µs, 32 × 24 × 504 × 24, 9 samples of 16 passes. Speedups relative to scalar.
| Gate | Scalar | AVX2 | AVX-512F |
|---|---:|---:|---:|
| Bilinear | 554.60 | 174.67 (3.18×) | 178.07 (3.11×) |
| ReGLU | 1032.30 | 265.16 (3.89×) | 274.36 (3.76×) |
| HardSwish | 856.01 | 283.72 (3.02×) | 239.12 (3.58×) |

`aletheia audit-check` PASS. Extended hygiene scan and 2/2 scripts PASS. WEIGHTS=0, leaks=0, bare asserts=0, caches=0, warnings=0.
