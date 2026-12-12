# SmoothQuant activation migration verification · 2026-12-11

[Public repository](https://github.com/Moissanite-Labs/smoothquant-activation-migration-certs) · Apache-2.0 · main
Remote SHA `b034470ee76c0ed2a4ec5bfb0dd6ddf49c9272b6` matched local HEAD and anonymous clone.
- Fresh public clone in `/tmp` passed `make check` with OMP_NUM_THREADS=1 in 6.25 s, peak RSS 175,648 KiB. Clone removed.
- All 7 SHA-256 digests and byte-for-byte regeneration passed for 235 JSONL records.
- 80 gauge matrices (632 entries) and 32 normalization cases (581 entries) had zero residual. 80 minima passed 480 strict probes.
- 17 quantization cases covered 73 scale points. Also checked 246 clipping codes, 8 dead-channel cases and 12 binary32 drift witnesses.
- Two continuous optima were certified over 890 cells. The half-step product is constant on the frontier. Measured error can reverse.
- Native gauge passed 263 matrices, 1,052 entries, 1,710 balanced and 1,709 perturbed peaks.
- Native W8A8 checked 3,156 squared errors on 263 matrices. Midpoint beat both endpoints 262 times and lost once.
- Scalar, AVX2 and AVX-512F agreed bitwise at 18 lengths. Python rejected 3,173 mutations and C rejected 699 across three backends.
- Median gauge speedups over scalar were 3.25× AVX2 and 4.23× AVX-512F. W8A8 speedups were 2.50× and 3.93× respectively.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. Strict C11 PASS. ASan + UBSan PASS.
- `aletheia audit-check` PASS. Extended safety and host hygiene PASS. WEIGHTS=0. No leaks, bare asserts or bytecode caches.
