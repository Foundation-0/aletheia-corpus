# Combinatorial design certificates

[Public repository](https://github.com/Foundation-0/combinatorial-design-certs) · main · MIT 2026
Commit `7e23e77ba16399689b54af93795ad910e8f5dc10` verified in an anonymous clone.

- 43 exact records cover 10 Hadamard matrices, 8 conference matrices, 8 designs, 5 SRGs, 1 non-isomorphic pair and 11 obstructions.
- All 43 unit tests passed in each of the three isolated modes. All 16 Python files ran cleanly in each mode.
- Killed 183/183 source mutants and rejected 1,018/1,018 distinct corruptions, including 735 semantic changes.
- Sylvester orders 4, 8, 16 and Paley I orders 12, 20, 24, 28 and II orders 12, 28, 36 attain the exact Bareiss bound.
- Binary64 elimination lost precision at 28 and 36. Neither overflowed. Row parity excludes Hadamard orders 6 and 10.
- Symmetric conference orders 6, 10, 14, 18 exclude skew solutions via I+C. Skew examples pass at 12, 20, 24, 28.
- Fano, AG(2,3), PG(2,3–5) and both biplanes passed. S(3,4,8) covers all 56 triples exactly once.
- Fisher excludes (16,8,3,6,1). Bruck–Ryser–Chowla excludes plane orders 6 and 14 via primes 3 and 7.
- Shrikhande and rook share {6¹, 2⁶, (−2)⁹}. All 16 neighborhoods per graph distinguish C₆ from two triangles.
- SRG (21,8,1,4) forces multiplicities 72/5 and 28/5. SRG (28,9,0,4) fails the Krein condition.
- Scalar, AVX2 and AVX-512F each matched Python on 31 matrices and 275 vectors, with zero differing bits in 15,204 outputs per path.
- Paley-24 median AVX-512F time was 51.1 ns/vector, 859.94× faster than Python and 7.38× faster than scalar C11.
- Peak RSS was 17,064 KiB for the benchmark and 137,776 KiB for the largest clean build or test process. OMP_NUM_THREADS=1 and WEIGHTS=0.
- `make check`, byte-identical regeneration and `aletheia audit-check` passed. No leaks, caches or bare assertions. Clean working tree.
