# Homological algebra certificates

[Public repository](https://github.com/Foundation-0/homological-algebra-certs) · main · MIT 2026
Commit `c70a7cfc3b63b13dc47d798f84e8e40ca595e47c` verified by anonymous clone.

- 47 records comprise 18 integral, 4 geometric, 18 persistence, 4 stability and 3 binary64 contrasts.
- All 68 tests passed in each of the three isolated modes with no skips. All 20 Python files passed stdout parity.
- Killed 132/132 executable mutations and rejected 640/640 distinct corrupt proofs.
- Verified 39 Smith decompositions, integral inverses, boundary squares and Euler identities.
- H₁ is ℤ/2 for RP², ℤ ⊕ ℤ/2 for the Klein bottle and ℤ/m for Moore and lens spaces with m = 3, 5, 6.
- For RP² the tensor term gives β₁ = 1 over F₂ and the Tor lift contributes in degree 2. Rational β₁ = 0.
- Verified a simplicial retraction and a contraction of the reduced dunce hat chains.
- Torus and wedge both have Betti numbers (1, 2, 1). Their integral cup matrices are [[0,1],[-1,0]] and zero.
- Verified 119 bars (87 finite, 32 essential) and 6,216 inclusion ranks. Both filtrations attain d_B = ‖Δ‖∞ = 1/8 over F₂ and ℚ.
- For N = 2⁵⁵, 2⁸⁰, 2¹²⁰, binary64 QR and SVD report rank 1. Exact rank is 2 with factors (2,N) and both persistence pairs.
- Scalar, AVX2 and AVX-512F matched Python with zero differing reduced bits or barcode indices.
- Dense 6,145-cell median times were 318.13 ms Python, 67.76 scalar, 51.75 AVX2 and 47.95 AVX-512F.
- AVX-512F ran 6.64× as fast as Python and 1.41× as fast as scalar C. Sparse grid times favored Python, 3.52 vs 12.33 ms.
- Peak RSS was 42.94 MiB for benchmarking and 50,152 KiB for the fresh-clone test suite. OMP_NUM_THREADS=1, WEIGHTS=0.
- audit-check PASS. All 28 manifest entries verified. Regeneration produced no diff. Working tree clean.
