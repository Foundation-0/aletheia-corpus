# Orthogonal polynomial certificates

[Public repository](https://github.com/Foundation-0/orthogonal-polynomials-certs) · Apache-2.0 · main
Commit `46a887e8cc4ff5f432edf0a6f1d77a03ec6b88ab` matched a fresh public clone.

- 290 records cover 9 families, 117 Christoffel–Darboux identities, 108 interlacing pairs, 1 obstruction, 50 quadrature rules and 5 drift cases.
- 126 recurrence steps, 126 squared norms and 1,764 Gram entries passed with unit-mass measures.
- All 126 Hankel leading minors through H₁₃ were positive by exact LDLᵀ and Bareiss. For 2δ₀ − δ₁, det H₁ and the squared norm of x+1 both equal −2.
- 7,371 kernel coefficients and 117 positive confluent sums passed. Sturm chains certified 1,512 root intervals.
- Five quadrature rules at orders 1–10 passed 550 monomial checks through 2n−1. All 50 failed at 2n. Lobatto uses n+1 nodes. Eight rules list rational nodes and weights.
- At n=3, the degree-six errors were 4/175 for Legendre, −16/525 for Lobatto, 1/64 for semicircle, 1584 for discrete Chebyshev and 42636/49 for Hahn.
- All 189 exact Clenshaw values matched Horner. At degree 64 the binary64 fit gave 3349838355/16777216 instead of 7/4. Three rounded squared norms were negative.
- All 37 tests passed per mode with zero skips. Source mutations killed 140/140. Corrupt records rejected 1,085/1,085.
- C11 scalar, AVX2, AVX-512F and auto differed by zero bits in 165,496 Python comparisons and 109,728 native comparisons. C verified all Gram entries over 27 primes.
- At batch 8192, Chebyshev degree 12 reached 2.495× and 4.355× scalar on AVX2 and AVX-512F. Discrete degree 8 reached 1.848× and 2.452×. AVX2 Chebyshev degree 20 measured 0.979×.
- Strict build, address and undefined-behavior sanitizers passed. Clean make check peaked at 160,016 KiB RSS per process with OMP_NUM_THREADS=1.
- aletheia audit-check passed. All 15 Python files passed three isolated modes with identical stdout. Zero leaks, bare assertions or bytecode caches. WEIGHTS=0.
- SHA256SUMS verified all 26 other tracked files. The working tree is clean.
