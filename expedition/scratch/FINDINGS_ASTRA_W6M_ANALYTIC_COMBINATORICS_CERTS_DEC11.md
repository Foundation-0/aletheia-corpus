# Analytic combinatorics certificates · 11 December 2026

[Foundation-0/analytic-combinatorics-certs](https://github.com/Foundation-0/analytic-combinatorics-certs) · public · main · MIT 2026
Commit `4a2dc91748e007e26dee2b9286f2a156fe18fa73` matches the remote. Fresh-clone `make check` passed.

- 2,561 exact records in 19 families. All 37 tests passed in each of three isolated Python modes.
- 120/120 arithmetic mutations killed across 40 sites. All 772/772 distinct corruptions rejected.
- Euler product through degree 1,000 gave 1 followed by 1,000 zeros. p(1000) = 24061467864032622473692149727991.
- Ramanujan exact quotients passed 200/200 mod 5, 143/143 mod 7 and 91/91 mod 11. All 33 obstruction classes have witnesses.
- Odd and distinct counts agree through 250. Jacobi and the triangular identity agree through degree 300.
- Bareiss gave 1 for 26/26 Catalan Hankel determinants, both shifts, k = 0–12. Lagrange passed 328/328 coefficients.
- Both Stirling products equal I through row 25. Bell, Lah, derangements, paths and both domino series passed.
- At k = 12 binary64 cofactor expansion gave −8.49 × 10²⁶ and pivoted elimination gave 0.899049. Exact determinant 1.
- Binary64 first rounded p(301). For n ≥ 50, false rejections were 112/150, 79/93 and 40/41 mod 5, 7 and 11. Unsigned 64-bit overflow starts at p(417).
- Scalar, AVX2 and AVX-512F agreed on all 72,072 residues and 9,009 full integers. Standalone C11 divisor-sum checks passed.
- AVX-512F partition and convolution kernels measured 118.13× and 90.30× Python, 5.32× and 5.97× scalar. Full calls measured 4.35× and 13.38× Python.
- Single-threaded peak RSS was 18.44 MiB in the benchmark and 136.06 MiB for the largest clean-check process including compilation.
- `aletheia audit-check` PASS. All 11 Python files had identical stdout in three modes. Safety scan clean. WEIGHTS=0.
- SHA256SUMS verified 20 files excluding itself. Clean worktree, zero leaks, bare assertions or bytecode caches.
