# Mixture-of-Depths token routing verification — 2026-12-11 CT

- [Public repository](https://github.com/Moissanite-Labs/mixture-of-depths-token-routing-certs) · Apache-2.0 · clean `main`
- Remote HEAD and anonymous clone SHA `63f58dfcf6ac080f1239fbe916b4511ca1cc6f74`
- Fresh public clone in `/tmp` passed `make check` in 8.29 s, OMP_NUM_THREADS=1, peak RSS 161,792 KiB (158 MiB). Clean afterward, clone removed.
- PASS in `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. Zero warnings.
- 1,592 exact certificates in 7 JSONL files. Byte regeneration and SHA256SUMS PASS.
- 180 blocks, 456 costs, 204 leakage, 448 threshold, 28 ties, 168 depth, 108 binary32.
- 204/204 earlier outputs changed under score-only interventions. Threshold counts below/equal/above capacity 264/63/121.
- 6,015 exhaustive cases, 54,894 subsets, 21 calibrated laws, 859,671 suffix pairs.
- Global top-C changed 142,310 prefix masks and 71,432 prefix outputs. All three causal policies had zero changes.
- Strict C11 and ASan + UBSan PASS on scalar, AVX2 and AVX-512F. Zero differing bits across 17,095 pairs.
- Native pairs with earlier mask flips 10,810, output leaks 10,385, causal leaks 0.
- Mutations rejected per Python mode 13,478/13,478 and per C backend 22/22 (66/66 per build).
- Verification benchmark from public clone, T=65, 263 pairs, median of 9 samples of 3 runs.
- Scalar 10,036.3 ns/pair, AVX2 2,073.3 ns/pair (4.841×), AVX-512F 1,513.1 ns/pair (6.633×).
- `aletheia audit-check` PASS. Extended safety and host-hygiene scan PASS. Both verification scripts passed all audit modes.
- 20 tracked files. WEIGHTS=0, bare asserts=0, caches=0, host paths=0, secrets=0, internal IDs=0, model/vendor names=0.
