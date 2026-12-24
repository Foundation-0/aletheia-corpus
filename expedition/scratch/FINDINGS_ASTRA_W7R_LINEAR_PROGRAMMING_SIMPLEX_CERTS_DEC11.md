# Exact linear programming certificates

[Public repository](https://github.com/Foundation-0/linear-programming-simplex-certs) · Apache-2.0 · main
Commit `264e7670e3f0a3dd88bdd69149a48516fc59925d` matches the public branch and clean local checkout.

- 65 records verified, including 17 optimal pairs, 14 Farkas certificates and 14 improving rays.
- The other records cover 4 matrices, 7 pivot paths, 5 forgeries and 4 rounding failures.
- All 17 optimal pairs have zero gap and exact row and column complementarity. The forged pair has gap 3.
- The three TU matrices have 375 signed minors, 88 feasible bases and 50 integral vertices.
- The triangle has determinant 2 and optimum 1/2 versus 1/3 over integers. All four matrices total 394 minors.
- Both Beale tableaux repeat after 6 Dantzig pivots at 0. Bland reaches 1 in 7 pivots and 5/4 in 6.
- Klee–Minty dimensions 3, 4 and 5 visit 8, 16 and 32 vertices with optima 125, 625 and 3125.
- Binary32 and binary64 round N+1 to N at N = 2^24 and 2^53. Each accepts slack −1 as 0. The scaled basis determinant falls from −1 to 0.
- 37 tests passed per mode across 14 Python files with identical stdout in all three isolated modes.
- 127/127 verifier mutants killed and 715/715 distinct corrupt records rejected.
- Scalar, AVX2, AVX-512F and auto matched the oracle with 0 differing bits across 198 matrix shapes and 110 pivot cases.
- All 78 trace pivots replayed with 311 row updates and 2,992 one-bit claim rejections per dispatch selection.
- Strict C11 and ASan/UBSan each passed 7,211 checks. The portable build passed 3,609.
- At 256 × 512, residual throughput was 922.03, 2797.14 and 3396.20 million coefficients/s for scalar, AVX2 and AVX-512F. Speedups were 3.03× and 3.68×.
- Peak process RSS was 159,484 KiB during the clean build and tests. OMP_NUM_THREADS=1 and WEIGHTS=0.
- audit-check PASS, including 14/14 scripts under strict parity. Zero leaks, bytecode caches or bare assertions.
- A fresh public clone passed all 23 payload checksums, record verification and the test suite.
