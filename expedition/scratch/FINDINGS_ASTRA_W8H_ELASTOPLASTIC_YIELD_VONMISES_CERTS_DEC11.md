# 3D elastoplastic yield certificates · 2026-12-11

- [Public repository](https://github.com/aska-physical/elastoplastic-yield-vonmises-certs) · Apache-2.0 · default branch `main`
- Remote commit `b99a698d2b7fd676c3806c34c38d43ae96f98934` matches local HEAD and the anonymous clone.
- Clean local and anonymous public clone `make check` PASS with `OMP_NUM_THREADS=1`. The temporary clone was removed.
- Public clone elapsed time 8.177 s, peak RSS 151,768 KiB.
- All five deterministic JSONL tables reproduced byte for byte. SHA256SUMS PASS for 4,611 rows.
- All 11 polynomial identities and 512 rational certificates passed with zero residual.
- Each of the four families has 128 rows. All 8,128 normalized Drucker pairs passed.
- Two Euler steps reached 19/16 squared equivalent stress at unit strength. Six binary32 false positives reproduced.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error` with zero warnings.
- Strict C11 PASS. Combined ASan + UBSan PASS with zero diagnostics.
- Scalar, AVX2 and AVX-512F each matched 4,099 × 10 oracle outputs with zero differing bits across eight prefix lengths.
- Both criteria admitted 1,788 rows, only von Mises admitted 309, and both rejected 2,002.
- Rejected 4,992 field mutations, 11 coefficient faults, 62 corrupt streams and 387 native injections.
- Public clone medians over 9 samples × 256 batches of 4,099 rows per kernel follow.
- Scalar 19.322 ns/row · AVX2 3.541 ns/row (5.456×) · AVX-512F 2.470 ns/row (7.823×).
- `aletheia audit-check` PASS for 24 files. All six scripts passed the three-mode audit and the safety scan passed.
- WEIGHTS=0. Zero bare asserts, caches, host paths, secrets, internal IDs or model/vendor names in the published files.
