# Exact orthogonal polynomials and quadrature · 2026-12-11
[Public repository](https://github.com/Foundation-0/orthogonal-polynomials-legendre-laguerre-certs) · Apache-2.0
Remote main and HEAD match 067c3ca4bd1c5d5a3f3331eb1c49f98e67707555.
Anonymous clone in /tmp passed make check in 4.70 s with OMP_NUM_THREADS=1. Both trees clean. Temporary clone removed.
Peak process RSS 170,916 KiB. Process tree sampled every 5 ms peaked at 179,016 KiB.
8 JSONL files, 269 rows. SHA256SUMS PASS. Regeneration byte-identical.
SHA256SUMS digest a8fc5b483496bf04c226a7788a504d15a9a26d925a185690ee46cf28cd224e4c
Python -I -B, -I -O -B and -I -B -W error PASS with identical reports. All 2,343 mutations rejected.
83 polynomials, 921 coefficients, 83 ODEs. Legendre through 25, H, He and L through 18. All 1,708 Gram entries exact.
Christoffel–Darboux n=0..24, 6,200 bivariate and 625 diagonal coefficients, 11,025 grid pairs. Zero residuals.
Turán n=1..24, 24 positive square decompositions, 504 probes including 96 strictly negative exterior values.
Gauss n=1..5, 15 nodes, 30 exact monomials by division and radicals, 5 first missed moments and 5 squared-polynomial obstructions.
Newton–Cotes 1..12 panels. First negatives at 8. On [0,1], w2=w6=−464/14175 and w4=−454/2835. Nine panels are positive.
P40 at 0x1.ff19035a30736p-1 gave relative errors 157933.732022 for Horner and 6.25817678727e−14 for Bonnet.
Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F matched bit for bit on 38,025 grid values and 196 Gram entries.
845 grid pairs, 5,070 kernel checks, 4,225 determinants. All 288 native faults rejected per backend per build.
Fresh clone medians over nine samples of 500 full batches, scalar 26.570 µs, AVX2 13.513 µs (1.966×), AVX-512F 8.729 µs (3.044×).
aletheia audit-check PASS locally and on clone. Extended scan PASS. WEIGHTS=0. Zero leaks, host paths, internal IDs, caches, bare asserts or warnings.
