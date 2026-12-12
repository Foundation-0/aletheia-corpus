# ALiBi and sliding-window attention verification | 2026-12-11

- [Public repository](https://github.com/Moissanite-Labs/alibi-sliding-window-attn-certs) · Apache-2.0 · clean main
- Remote main, local HEAD and anonymous clone matched `d4976760d425062ef5231525b79457d2be2645d1`.
- Fresh public clone in `/tmp` passed `make check` in 13.246 s with OMP_NUM_THREADS=1 and peak RSS 143,352 KiB. Clean status verified and clone removed.
- Regeneration and SHA256SUMS passed for 604 rows across two JSONL tables.
- Python PASS in all three modes `-I -B`, `-I -O -B` and `-I -B -W error`.
- 60 slopes (28 dyadic, 32 radical), 196,860 shifts, 9,180 formal tail identities, 60 crossovers and 28 binary32 absorption witnesses.
- 544 window configurations, 73,984 ordered pairs per stage (local, global, local again), 64 blindness cases and 16 sink examples.
- Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F agreed over 1,176 matrices and 1,415,872 lanes per engine, seven fields, zero differing bits.
- Rejected 70 Python mutations, 2,705 native corruptions and 9 C operator mutants. Two forced fallback tests passed.
- `aletheia audit-check` PASS on 17 files. Extended scan PASS with 3/3 scripts. WEIGHTS=0, no leaks, host paths, internal IDs, forbidden names, bare assertions or bytecode caches.

Median kernel speedup over scalar in the public clone, nine samples of 8,192 calls on 256 lanes each.

| Kernel | AVX2 | AVX-512F |
| --- | --- | --- |
| Score and crossover | 3.694× | 7.225× |
| Mask and cone | 3.767× | 6.997× |
| Edge counts | 5.648× | 6.859× |
