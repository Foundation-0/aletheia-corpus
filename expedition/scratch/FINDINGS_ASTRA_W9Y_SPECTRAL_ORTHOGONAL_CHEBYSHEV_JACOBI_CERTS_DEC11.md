# Spectral polynomial certificates · 2026-12-11
https://github.com/Foundation-0/spectral-orthogonal-chebyshev-jacobi-certs
Public main · Apache-2.0 · remote HEAD e46a1b78f7687a9fd3623bcc757c5af1c60f9ded
Anonymous clone in /tmp matched HEAD. make check PASS in 10.22 s with OMP_NUM_THREADS=1. Clean tree, temporary clone removed.
Peak process RSS 157,560 KiB, sampled process-tree peak 165,372 KiB at 5 ms intervals.
9 JSONL files, 6,206 rows, SHA256SUMS verified. Regeneration produced identical bytes.
SHA256SUMS digest c070ba0b7b86099ee38711d9aed313975cfbae6dcf581844db80b78a617e943a
Python -I -B, -I -O -B and -I -B -W error PASS with identical output. All 3,438 mutations rejected.
342 polynomials, 3,249 coefficients through n=17, Jacobi α,β=0..3. Zero discrepancies and 3,211 exact Gram entries through n=12.
323 Christoffel–Darboux identities, 1,938 evaluations, 289 compositions, 17 Pell checks and 170 Clenshaw series. Zero residuals.
Minimax n=1..16 passed 152 extrema, 136 vanishing moments and 30 strict sign witnesses.
63 quadrature cases, 1,024 moments and 63 sharp obstructions. Degrees 2n−1 Gauss, 2n−2 Radau, 2n−3 Lobatto. Two-node Gauss uses ±√3/3.
Runge 14 grids, 56 probes. Degree 14 error 6.89993 at ±19/20 and 7.19201 at ±24/25. Clustered probe errors fell below 0.1 from the outset.
146 rounding records. Horner at 1 is exact through n=36. First failures at n=38 for binary32 and n=81 for binary64.
Strict C11 and ASan + UBSan PASS. Scalar, AVX2 and AVX-512F matched on 247 Chebyshev and 1,458 kernel cases.
1,176 native batches, zero differing bits, all 990 injected faults rejected per build.
Fresh clone medians in ns/point, scalar / AVX2 / AVX-512F, seven rounds, 64 × 4,099 points per timing.
Chebyshev n=16 · 21.32 / 10.90 (1.96×) / 6.90 (3.09×)
Legendre n=7 · 14.00 / 4.63 (3.03×) / 3.58 (3.91×)
Jacobi (1,0) n=4 · 8.64 / 3.33 (2.60×) / 2.56 (3.38×)
aletheia audit-check PASS locally and on clone. Extended scan PASS. WEIGHTS=0, zero leaks, host paths, internal IDs, bare asserts, caches or warnings.
