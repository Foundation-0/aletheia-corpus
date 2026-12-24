# Nuclear binding, reaction thresholds and decay chains · 2026-12-11
[Public repository](https://github.com/aska-physical/nuclear-binding-qvalue-decay-certs) · Apache-2.0 · main
Remote commit `537b6a53d89d0d2694d82ad8768ebfdb0a6ae36e` matches the local HEAD and anonymous clone.
- Fresh public clone in `/tmp` passed `make check` in 10.685 s with OMP_NUM_THREADS=1 and peak child RSS 158,824 KiB.
- Regeneration matched all four SHA256SUMS entries and left the checkout clean. Temporary clone removed.
- 721 JSONL records cover 14 SEMF families, 50 reactions, 585 kinematic cases and 72 decay cases.
- 13,444 integer charges, 182 term decompositions and 7 even-even pairs. Weak Q includes rest-mass conversion.
- 243 endothermic scatterings and 108 forbidden decays. Exact identities have zero residual.
- 60 chain samples, 6 repeated poles and 6 binary32 conservation failures, including 4 negative terminal populations.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. Each rejected 14,130 mutations.
- Strict C11 PASS. ASan and UBSan PASS. Scalar, AVX2 and AVX-512F each rejected 502 faults.
- Each native kernel verified 32,771 rows with zero differing bits. Bateman covers four states and six rate permutations.
- Clone benchmark reports the median of seven samples of 2,048 calls on 512 rows. Speedups are relative to scalar.
- Reactions measured 13.361 ns/row scalar, 5.597 AVX2 (2.387×), 4.957 AVX-512F (2.695×).
- Bateman measured 5.976 ns/row scalar, 2.239 AVX2 (2.669×), 2.240 AVX-512F (2.668×).
- `aletheia audit-check` PASS. Extended audit PASS on 19 files and 3/3 scripts. WEIGHTS=0.
- No bare asserts, caches, host paths, secrets, internal identifiers or model/vendor names in published files.
