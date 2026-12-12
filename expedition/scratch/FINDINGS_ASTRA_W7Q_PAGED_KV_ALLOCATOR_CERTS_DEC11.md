# Paged KV allocator verification receipt

[Public repository](https://github.com/Moissanite-Labs/paged-kv-allocator-certs) · Apache-2.0 · main
Commit `f79a1dcf62405174684bd0c57c442bb744c492bc` matches the public branch.
Fresh anonymous clone passed `make clean verify`. Local working tree clean.

- 281 records verified across 32 batches, 4 tight bounds, 240 steps, 4 obstructions and 1 reachability summary.
- 35 Python tests passed per mode. All 14 Python files passed all three isolated modes with identical stdout.
- 133/133 source mutants killed (47 attention, 64 pool, 22 C). 1,840/1,840 corrupt records rejected.
- Bijection checked on 3,312 live slots in 128 requests across B = 4, 8, 16, 32. Zero rational residual.
- 8,272 scores and 9,856 outputs checked for dot-product attention without softmax.
- Tail waste 528 ≤ 1,792 versus 2,448 contiguous. The sharp bound R(B−1) is attainable and below RB.
- Eight 30-step histories, 24 fresh CoW copies and 80 safe evictions. Zero count, conservation or sibling-byte errors.
- Two pages, two names, B = 4, one token value. 5,008 states, 24,960 transitions and 19,282 atomic rejections.
- Missing CoW flipped 6 to −4. Live eviction exposed stale bytes. Leak and double release gave 1 and 3 for M = 2.
- Two different chains shared tag 132. Exact radix matching assigned disjoint page tables.
- C11 scalar, AVX2, AVX-512F and auto agreed on 859 cases, 6,872 attention calls and 1,032 copies. 23 invalid calls rejected.
- Python and C agreed on 1,536 batch calls and 2,272 live tenant calls. ASan and UBSan passed.
- Measured AVX2 / AVX-512F attention speedup over scalar was 2.42× / 4.18× for int8 and 1.54× / 2.59× for int16.
- Peak child RSS for the clean verification build was 145,140 KiB. OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check --json` PASS. Clean-tree safety scan PASS. All 25 non-manifest files verified by SHA256SUMS.
