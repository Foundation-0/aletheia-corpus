# Foundation-0/p-adic-certs
Local repo `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5g-p-adic-certs` on clean main, no remote. MIT, 2026 Foundation-0 Contributors.
Commit `c54e73392309f50b135b916a339cdd27b25df80e`
SHA256SUMS SHA-256 `9fc3bc1946acd5ea174e0218fcd56e4cd6b856f5e4b1833290976b4004723ff5` (34/34 verified).
20 classical results and criteria in docs/results.md, 14 record types, 3,010 certificates. WEIGHTS=0.
Tags 10–14 cover 1,359 valuations, 294 triangles, 672 ball pairs, 150 product formulae, 33 primality tests (21 primes).
Tags 20–21 cover 119 polygons (155 edges, 53 Eisenstein, 29 shifted, 17 cyclotomics, 71 Dumas), 90 Strassmann bounds (78 sharp).
Tags 30–32 cover 102 Hensel traces (358 steps), 5 modular obstructions, 52 Teichmüller tables (58,596 ordered products).
Tags 40–41 cover 96 Hilbert pairs (301 places), 22 forms (12 ternary, 6 quaternary, 4 quinary) with 11 primitive zeros and 11 obstructed.
Tags 50–51 cover 11 ordinary and 5 scaled Hilbert systems, 163 digit vectors and zero exact residuals.
For x²−17 at 2, seed 3 has e=3>2d=2. For x²−5 at 2 equality fails to lift. For x²−7 at 7, seed 7 has e=1<2d=2.
The ternary (3,4,−5) fails at {3,5} and passes at 2. The quaternary (1,1,−7,−7) fails at {2,7}. A fifth square gives (1,2,1,1,3).
The 13×13 system uses nine base-107 digits for the certified reconstruction, v=396. Binary64 relative error 29.37%. The log κ bound is family-specific.
Python -I -B with and without -O and -W error in all four combinations, C11 -O3 and ASan/UBSan emitted identical SHA-256.
`528c105cdf24651923d5f613b3cd6821c3c2c6b99f606bb43e0fcca047b47b5b`
2,066 mathematical cross-checks passed. Mutants killed 72/72 records, 22/22 encoding, 24/24 Python and 24/24 C sources, total 142/142. Zero sanitizer errors.
One warm-up then three runs, OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="". Median Python 319733022 ns, C 7467591 ns, 42.82× speedup. Peak RSS 18484 KiB.
Law-4 novelty tag — N0 mathematics, N1 engineering candidate for independent cross-language exact certification.
