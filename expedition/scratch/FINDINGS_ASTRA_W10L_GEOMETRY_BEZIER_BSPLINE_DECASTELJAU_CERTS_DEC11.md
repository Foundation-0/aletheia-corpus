# Geometry certificate verification · 2026-12-11
[Public repository](https://github.com/Foundation-0/geometry-bezier-bspline-decasteljau-certs) · Apache-2.0 · main
Remote SHA `505d50a99a7c030a6a73e88f6973747b9e0d47c6` matches local HEAD and the anonymous clone.
Fresh public clone in `/tmp` passed `OMP_NUM_THREADS=1 make check` in 8.89 s. Clean tree verified and temporary clone removed.
Peak RSS 178,008 KiB (173.8 MiB), including compilation.
SHA256SUMS passed for all 3 JSONL files. Regeneration matched byte for byte.
98 records cover 13 basis matrices, 39 Bézier curves, 24 Boehm insertions, 3 corners, 3 NURBS and 16 other witnesses.
445 Bézier grid positions per original/left/right family, 156 affine sections, zero exact identity residuals.
Degree elevation contracts the bound for nonzero second differences. The quadratic example drops from 1/2 to at most 1/4.
Insertion preserves smoothness. The ordinate perturbation gives a derivative jump squared of 25p²/9.
Python PASS in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`). All 106 semantic mutations rejected in each.
Strict C11 PASS with -Wall -Wextra -Werror -Wpedantic. ASan + UBSan PASS on all 3 paths.
4,752 rows × 19 outputs = 90,288 int64 values per kernel, 0 differing bits. Independent rational cross-check PASS.
C rejected 42 faults per kernel, 126 total across scalar, AVX2 and AVX-512F.
Clone medians, 7 trials × 32 passes, in ns/row. Scalar 175.19, AVX2 45.24 (3.873×), AVX-512F 23.96 (7.312×).
`aletheia audit-check` PASS. Extended safety and host-hygiene scan PASS with both scripts verified in 3 modes.
WEIGHTS=0. No bare assertions, caches, warnings, host paths, secrets, internal IDs or model/vendor names in tracked sources.
