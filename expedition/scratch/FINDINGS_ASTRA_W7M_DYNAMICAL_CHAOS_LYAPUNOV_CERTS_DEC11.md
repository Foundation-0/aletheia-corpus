# Exact dynamics verification receipt

[Public repository](https://github.com/Foundation-0/dynamical-chaos-lyapunov-certs) · Apache-2.0 · main
Local and remote commit `ca7f3cd5657ba76037f33fa4a5dca07e2ae7c76c`. Working tree clean.

- Independent Python and C11 verifiers accepted 148 records across 15 kinds.
- All 42 Python tests passed in each of three isolated modes, 126 executions.
- Killed 111/111 source mutations, including 16 disabled guards. Both verifiers rejected 1,575/1,575 distinct corruptions and seven invalid files.
- Address and undefined-behavior sanitizers passed, including 1,452 native batches per map and the corruption suite.
- Logistic boundaries at 1, 3 and 1+√6. The last lies strictly between 3.449489 and 3.449490.
- Sharkovsky witnesses 2/7 → 4/7 → 6/7 → 2/7 and 2/9 → 4/9 → 8/9 → 2/9 have multipliers +8 and −8. Tent periods 1–8.
- Ulam–von Neumann identity T₂(1−2x) = 1−2L₄(x). Exact Chebyshev coefficients through degree 16.
- Arnold cat determinant 1, exponent sum 0, least orders on 63 grids through N=64. Maximum P(50)=150. Baker bijections cover 700 cells.
- Nearest binary64 1/7 reaches 0.5 at step 53 and zero at 54. Rounded 2/7 reaches zero at 53. Exact period three persists for 10,002 steps.
- Logistic seed 249997/500000 first exceeds a 1/4 gap at steps 13 and 38 in binary32 and binary64.
- Zero differing bits across scalar, AVX2, AVX-512F, automatic dispatch and the integer oracle.
- Median speedups over scalar for AVX2 and AVX-512F were 7.37× and 17.08× for cat, 5.39× and 8.25× for doubling, 5.77× and 8.78× for tent.
- Clean `make check` peak RSS 143,388 KiB. OMP_NUM_THREADS=1 and WEIGHTS=0.
- `audit-check` PASS on all 26 tracked files, 10/10 scripts passed all three modes. No leaks, bytecode caches or bare assertions.
- SHA256SUMS verified all 25 other tracked files.
