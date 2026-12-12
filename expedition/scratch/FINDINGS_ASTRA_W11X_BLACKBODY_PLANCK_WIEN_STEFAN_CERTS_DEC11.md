# Blackbody radiation verification • 2026-12-11
Public [aska-physical/blackbody-planck-wien-stefan-certs](https://github.com/aska-physical/blackbody-planck-wien-stefan-certs) · Apache-2.0 · clean main
Remote SHA `2089a8e07cd2dc0f67600c189e0bf629ef2a9ed9` matched the local and anonymous clone heads.
- PASS local and anonymous fresh clone `make check`, OMP_NUM_THREADS=1. Clone check 6.89 s, peak RSS 142,472 KiB. Clean clone removed.
- PASS deterministic regeneration, 6/6 SHA256SUMS entries, 587 JSONL rows.
- PASS 276 spectral samples, 0 violations. Four peak signs + − + −, xλ/xν > 1.759.
- PASS 17 series coefficients, degree 16, zero Cauchy residuals. 15 moments and 8 even zeta coefficients.
- PASS ζ(4) = π⁴/90. Machin π width < 10⁻⁴⁵. Both 256-term telescoping and 4,000,000-term integral-test widths < 10⁻²⁰.
- PASS 256 state pairs, 19 UV budgets, Wien flux deficit > 7.6%, binary64 cancellation and binary32 overflow.
- PASS Python `-I -B`, `-I -O -B`, `-I -B -W error` with identical output. Rejected 4,145 exact and 12 floating mutations.
- PASS strict C11 release and ASan + UBSan with leak detection. Scalar, AVX2, AVX-512F differed by 0 bits.
- Native batches covered 4,096 spectra including 4 endpoints, 4,096 state pairs and 49,160 rejected faults per engine.
- Fresh-clone kernel medians used 9 samples × 512 batches and excluded rational setup.
- Spectrum scalar 4.153 ns/row, AVX2 1.550 (2.68×), AVX-512F 0.908 (4.58×).
- Gas scalar 4.358 ns/row, AVX2 1.412 (3.09×), AVX-512F 0.915 (4.77×).
- PASS `aletheia audit-check` and extended safety scan with 3/3 scripts. WEIGHTS=0, leaks=0, bare assertions=0, caches=0, warnings=0.
- Public text inventory passed with 19 files and no host paths, internal IDs or model/vendor names in README or code.
