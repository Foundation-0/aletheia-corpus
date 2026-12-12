# Lattice arithmetic verification receipt

[Foundation-0/pqc-lattice-ntt-certs](https://github.com/Foundation-0/pqc-lattice-ntt-certs) · public · main · MIT 2026
Commit `413915e959765f7e137c651da7fba75ec792d9a3`. A fresh clone passed checks and reproduced the corpus byte for byte.

- 255 records verified across 4 roots, 2 wrong twiddles, 66 products, 156 reductions, 10 LWE, 16 SIS and 1 FFT witness.
- 37/37 tests passed in each of three isolated modes. All 16 Python files had identical stdout across modes.
- 1,660/1,660 live multiplier mutations killed and 1,050/1,050 corrupt records rejected. C rejected 196/196 forged lattice claims.
- ML-KEM, q=3329, root 17 of order 256, 128 quadratic factors. All 8,448 product coefficients matched.
- ML-DSA, q=8380417, root 1753 of order 512, 256 linear factors. All 8,448 product coefficients matched.
- Scalar, AVX2 and AVX-512F agreed bit for bit. Standalone C checked another 35 products per ring. Scalar-only and sanitizer runs passed.
- Montgomery and Barrett checks covered 131,072 signed 16-bit input/modulus pairs, wider endpoints and six signed overflow records.
- LWE recovered 6/10 messages. For q=4k+1 with upward rounding, recovery requires −k ≤ Δᵢ ≤ k−mᵢ. Uniform radii are 831 and 2,095,103.
- The strict q/4 claim fails at bit 37 for noise +k on a one. At norm k+1, bits 37 and 113 flipped for each modulus.
- SIS and Module-SIS accepted four short solutions and rejected four each with excessive norm, nonzero syndrome or zero vector.
- Binary64 FFT corrupted 215/256 residues locally, including 266 instead of 259 at index 255. The exact NTT matched 256/256.
- Single-thread AVX-512F forward NTT, median of seven samples at batch 256, in ML-KEM then ML-DSA order.
- 229.8 and 249.8 ns/NTT, 4.3523 and 4.0028 Mpoly/s, 7.17× and 8.14× scalar C, 760.62× and 846.14× Python.
- Peak RSS measured 23,204 KiB for the benchmark and 28,628 KiB for tests. OMP_NUM_THREADS=1 and WEIGHTS=0.
- audit-check PASS. All 30 source-tree files scanned, zero leaks, caches or bare assertions. Optional safety and host hygiene scans passed.
- SHA256SUMS verified all 29 other tracked files. The local branch is clean and matches public main.
