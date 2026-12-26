# Schwarzschild geodesic certificates · 2026-12-11
[Public repository](https://github.com/aska-physical/general-relativity-schwarzschild-geodesic-certs) · Apache-2.0 · main
Remote commit `7c8b176c50409dd6cec8a84722976ee5d13d6b1a` matches the local and anonymous clone HEADs.
- PASS on clean local and anonymous public clones with `OMP_NUM_THREADS=1 make check`. Temporary clone removed.
- Public run took 5.86 s with peak child RSS 147,384 KiB and empty stderr.
- All six SHA-256 digests and byte-for-byte regeneration passed for 4,669 JSONL rows.
- Geometry 60, timelike orbits 85, rays 120, geodesic states 245, observables 60, native 4,099.
- 26 Laurent identities reduced to zero. Eight binary32 witnesses gave six sign reversals and two lost signs.
- Fixed-L circular V″ uses 2M(r−6M)/[r³(r−3M)]. At M=1, r=8, V″=1/640.
- Weak-field certificates cover leading coefficients and the one-way Shapiro logarithm argument.
- PASS in all three python3 modes `-I -B`, `-I -O -B`, `-I -B -W error`. All 18,087 Python mutations rejected per mode.
- Strict C11 PASS. ASan and UBSan PASS. Each backend matched all 32,792 int64 outputs with zero differing bits.
- Each backend detected 15 input mutations and 4,096 single-bit faults. All 64 native interface corruptions rejected.
- Public clone kernel medians over nine rounds of 1,000,156 rows each, measured on this host.
- Scalar 6.116 ns/row (1.000×), AVX2 1.870 ns/row (3.270×), AVX-512F 1.627 ns/row (3.759×).
- `aletheia audit-check` PASS locally and on clone. Extended safety and host hygiene PASS. WEIGHTS=0.
- 22 tracked files, zero warnings, bare assertions, bytecode caches, host paths, secrets or internal identifiers.
