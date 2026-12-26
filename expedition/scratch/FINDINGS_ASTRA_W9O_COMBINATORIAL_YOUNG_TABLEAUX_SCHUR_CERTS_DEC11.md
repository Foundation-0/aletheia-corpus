# Young tableaux and Schur certificates · 2026-12-11 · PASS
- [Foundation-0/combinatorial-young-tableaux-schur-certs](https://github.com/Foundation-0/combinatorial-young-tableaux-schur-certs) is public under Apache-2.0.
- Remote `main` and local HEAD both resolve to `08f1bd9568bad577fb92248dd73bbcd9c6a92aae`. Working tree clean.
- Anonymous clone in `/tmp` passed `make check` in 13.077 s with OMP_NUM_THREADS=1 and peak child RSS 148,772 KiB. Clone removed.
- Regeneration reproduced 9,579 records in six JSONL files byte for byte. SHA256SUMS passed.
- All 271 partitions through size 12 and 189,079 SYT passed hook, enumeration, branching, duality and both dimension sums.
- RSK passed 5,913 permutations, 351 involutions, full image, round trips and inversion symmetry with zero collisions.
- LIS, LDS and 40,319 Greene maxima per direction passed with zero exceptions.
- Kostka passed 209 ordered pairs, 117 positive and 92 zero, including two incomparable pairs in both directions.
- Jacobi–Trudi passed 3,168 evaluations against 186,329 SSYT terms. Six binary64 witnesses cover rounding and overflow.
- Python `-I -B`, `-I -O -B` and `-I -B -W error` passed with identical output and 93 mutations rejected.
- Strict C11, ASan and UBSan passed. Scalar, AVX2 and AVX-512F differed by zero bits across exhaustive tests and 43 adversarial batches.
- Native coverage was 2,713 hooks, 12,647 dominance pairs, 84,503 SYT and 10,227 SSYT candidates per width. Python replay matched 11,943 tableaux per width.
- `aletheia audit-check` and extended script and safety checks passed. WEIGHTS=0. No leaks, bare asserts, caches, warnings, internal IDs or model/vendor names.
- Speedups over scalar use median CPU time from seven samples of 64 calls on 4,093 cases in the public clone.

| Kernel | AVX2 | AVX-512F |
| --- | ---: | ---: |
| dominance | 1.43x | 2.61x |
| hooks | 1.30x | 2.61x |
| SYT32 | 7.33x | 9.28x |
| SSYT32 | 8.81x | 9.62x |
| SYT64 | 3.78x | 4.76x |
| SSYT64 | 3.70x | 4.13x |
