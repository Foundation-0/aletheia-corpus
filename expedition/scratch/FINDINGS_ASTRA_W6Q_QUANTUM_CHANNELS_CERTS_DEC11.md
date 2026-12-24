# Quantum channel certificates

[Foundation-0/quantum-channels-certs](https://github.com/Foundation-0/quantum-channels-certs) is public on main under MIT.
Commit `5dd1745d802c873ff3616f4cc40055632d4236dc` matches a fresh remote clone. All 27 manifest entries passed.

- 37 records cover 8 channels, 8 data-processing pairs, 3 obstructions, 9 Werner states, 1 Horodecki state, 6 cloning cases and 2 binary64 contrasts.
- All 8 CPTP channels passed Kraus completeness, Choi LDL† and partial trace, V†V and 37 matrix-unit reductions with zero residual. Independent C11 Gram verification passed 8/8.
- The transpose Choi matrix is SWAP with eigenvalue −1 and quadratic form −2. Incomplete damping loses 9/25 trace. A non-Hermitian trace-one input was rejected.
- Squared trace distance and relative entropy decreased strictly on 7 pairs and were preserved by the phase gate.
- Werner PPT ends at p = 1/3. The decomposable witness gives −1/8 at p = 1/2. Explicit product mixtures certify the separable side.
- Horodecki 3×3 at a = 3/5 has PSD ranks 7 and 6 before and after partial transpose. The range proof excludes 49/49 support pairs.
- No cloning of zero and plus is possible. Squared overlap changes from 1/2 to 1/4, leaving residual 1/4.
- At p = 1/3 + 10⁻¹¹ and for the trace-preserving Choi candidate, minima are −7.5×10⁻¹² and −10⁻¹⁴. A 10⁻¹⁰ tolerance accepts both. After ill-conditioned congruence binary64 Cholesky gives positive pivots despite exact negative pivots.
- Per run, 47 Python unit tests, 5,328 C checks, 159 batch/path comparisons and 74 kernel validation cases passed. Scalar-only and sanitizer builds passed.
- 136/136 distinct source mutants killed. 6,094/6,094 corruptions rejected across JSON Lines (5,067) and C streams (1,027).
- Scalar, AVX2 and AVX-512F matched the independent integer oracle bit for bit on 53 batches with 666 matrices including 520 densities.
- For 259 matrices of size 9×9, median CPU speedups over Python were 157.06× scalar, 497.80× AVX2 and 892.02× AVX-512F. SIMD speedups over scalar were 3.17× and 5.68×.
- Peak RSS was 29.98 MiB for the benchmark and 151.78 MiB for the largest build/test child. Single-threaded, WEIGHTS=0.
- audit-check PASS on 28 files. All 14 Python files passed all three isolated modes. Zero leaks, bytecode caches or bare assertions. Git tree clean.
