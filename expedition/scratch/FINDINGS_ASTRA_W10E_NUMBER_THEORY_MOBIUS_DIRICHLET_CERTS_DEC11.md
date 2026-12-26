# Dirichlet and cyclotomic verification · 2026-12-11
[Foundation-0/number-theory-mobius-dirichlet-certs](https://github.com/Foundation-0/number-theory-mobius-dirichlet-certs) · public · Apache-2.0
- Remote main `bcea829650c48c5a9a3c5fc829ef23488afc8b7c` matches local and anonymous clone. Clean worktrees.
- Local and anonymous public clone `make check` PASS. Clone ran in 20.46 s, OMP_NUM_THREADS=1, peak RSS 145,756 KiB. Temporary clone removed.
- 4 deterministic JSONL files, 1,320 rows. All 17 hashes PASS. SHA256SUMS digest `2b0f02ad3e8567dc86e8a1e53ef66d03b1baedc839839b5f098285bc0c078a0e`.
- Python PASS in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`). Zero warnings.
- N=1,024, 144 ring pairs, 1,728 triples, 100 subgroup pairs, 5,125 coprime index pairs, 3,072 summatory checks. Exact residual 0.
- 640 inverse entries and 7,810 small-ring cases. M(3) = −1, M(94) = 1, M(1,024) = −4.
- 120 cyclotomic products. First height 2 at 105, coefficients 7 and 41 both −2. All 2,304 Ramanujan inner products PASS.
- Python detected 25,690 data flips, 4,686 inverse faults and 3 drift corruptions per mode. Three exact drift controls equal 0.
- Strict C11, ASan, leak detection and UBSan PASS. 12,288 convolutions, 3,218 Horner points and 1,024 full-period inner products per implementation.
- Scalar, AVX2 and AVX-512F matched all 29,752 words per implementation, 0 differing bits. All 126 native mutations detected per build.
- Aletheia audit-check and safety scan PASS. WEIGHTS=0. Zero host paths, secrets, internal IDs, vendor or model names in README/code, bare asserts or bytecode files.

Public clone, median of seven process-time samples per table. Speedup relative to scalar.
| Kernel | Scalar µs | AVX2 µs | AVX2 speedup | AVX-512F µs | AVX-512F speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| Convolution | 43.578 | 33.023 | 1.320× | 28.609 | 1.523× |
| Horner | 28.416 | 29.824 | 0.953× | 22.789 | 1.247× |
| Ramanujan | 95.188 | 72.836 | 1.307× | 62.312 | 1.528× |
