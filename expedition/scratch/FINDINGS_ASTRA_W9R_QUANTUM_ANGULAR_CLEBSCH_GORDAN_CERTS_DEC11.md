# SU(2) angular momentum verification receipt
[Public main](https://github.com/aska-physical/quantum-angular-clebsch-gordan-certs/commit/76bd846a05b5572285b3e79b3c76cd8bbc619349) · Apache-2.0 · remote SHA `76bd846a05b5572285b3e79b3c76cd8bbc619349`
Local main and the anonymous clone matched the remote. Both working trees were clean.

- PASS for 36 spin pairs, 729 basis columns and 729 Casimir eigenvectors. All ladder, commutator and dimension residuals were zero.
- PASS for 2,353 CG and 3j entries in 288 blocks, 1,458 norms and 3,248 cross products. Both independent constructions agreed.
- Of 57,691 selection cases, 55,338 were forbidden. Admissible zeros included 14 odd reflection zeros and 46 other cancellations.
- The three candidate zeros had exact squares 1/30, 2/5 and 8/35. All 21 high-spin witnesses gave false nonzero results in both precisions.
- PASS for 8,470 direct 6j contractions, 16,940 orthogonality checks and 8,264 signed pentagons with 14,428 summands. All residuals were zero.
- PASS for 79,337 original and 79,337 wide jobs. Scalar, AVX2 and AVX-512F differed by zero bits. Strict C11, ASan and UBSan passed.
- All 277,634 Python mutations per mode and 238,891 C mutations per dataset were detected, including 880 repeated C controls.
- PASS for `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. All eight regenerated JSONL files and SHA-256 hashes matched.
- `aletheia audit-check` PASS, including extended script and safety checks. WEIGHTS=0. Zero leaks, host paths, internal IDs, vendor names, bare asserts or bytecode.
- Anonymous `OMP_NUM_THREADS=1 make check` passed in 20.06 s. Peak process RSS 143,880 KiB, sampled tree peak 151,788 KiB. Temporary clone removed.

Fresh-clone speedups relative to scalar use the median of five samples on this host.

| Kernel | Scalar ns/job | AVX2 | AVX-512F | Wide scalar ns/job | Wide AVX2 | Wide AVX-512F |
|---|---:|---:|---:|---:|---:|---:|
| Selection | 2.982 | 2.85× | 3.00× | 2.943 | 2.77× | 2.66× |
| CG normalization | 1.971 | 2.18× | 2.74× | 1.778 | 1.80× | 2.13× |
| CG inner products | 2.362 | 2.51× | 2.97× | 2.147 | 1.82× | 2.18× |
| 6j inner products | 1.736 | 2.29× | 2.67× | 1.761 | 1.81× | 2.16× |
