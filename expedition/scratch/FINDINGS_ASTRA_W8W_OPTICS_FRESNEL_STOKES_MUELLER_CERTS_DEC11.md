# Polarized optics verification · 2026-12-11
[Public repository](https://github.com/aska-physical/optics-fresnel-stokes-mueller-certs) · Apache-2.0 · default branch `main`
Remote commit `c31e24d6fde0dc2f659b1bd57619edbf31d92861` matches local HEAD and the anonymous HTTPS clone.
- PASS local and fresh public clone `make check` with `OMP_NUM_THREADS=1`. Clone clean and removed from /tmp.
- `make check` ran in 11.51 s in the fresh clone. Peak child RSS 149,260 KiB. Sampled process-tree peak 156,972 KiB.
- PASS deterministic byte regeneration and SHA256SUMS for 3 JSONL files, 606 certificates.
- 528 polarization records cover 8 states, 22 elements, 484 ordered products, 4 mixtures, 5 Malus tests, 2 trains and 3 obstructions.
- Composition and Jones purity residuals 0. Train intensities 0 and 1/8. Cloude minors −1/8, −5/64 and −1/4.
- 74 interfaces cover 2 normal, 24 oblique, 6 Brewster, 6 critical and 36 TIR cases. All 148 power residuals 0.
- 4 drift witnesses reproduce 4 native NaNs, with rounded margins −2⁻²³ and −2⁻⁵² and nonnegative exact margins.
- PASS Python `-I -B`, `-I -O -B`, `-I -B -W error`. Each run rejected 21,049 certificate and encoding mutations.
- PASS strict C11, ASan and UBSan. Scalar, AVX2 and AVX-512F agreed on 85,307 rows, 65 batch lengths, 0 differing bits.
- Rejected 11,136 native bit flips across three paths and 131 corrupt files per reader test.
- Fresh clone benchmark medians use 9 trials of 1,048,576 rows per path. Speedups compare with scalar on this host.
- Cascade and margin took 8.182 ns/row scalar, 1.375 AVX2 (5.95×), 1.198 AVX-512F (6.83×).
- Composition and defect took 18.114 ns/row scalar, 3.548 AVX2 (5.11×), 2.933 AVX-512F (6.18×).
- PASS `aletheia audit-check` and extended safety and host-hygiene scan. WEIGHTS=0. Zero warnings, bare asserts, caches, leaks, host paths, internal IDs or model/vendor names.
