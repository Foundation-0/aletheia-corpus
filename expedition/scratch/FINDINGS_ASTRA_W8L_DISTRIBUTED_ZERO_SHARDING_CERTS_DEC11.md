# Distributed ZeRO sharding certificates · 2026-12-11
[Public repository](https://github.com/Moissanite-Labs/distributed-zero-sharding-certs) · Apache-2.0 · main
Remote commit `026f0d0e5260ac3fb63714d81c29351faa7442ff` matches the clean working tree and anonymous clone.
Fresh public clone in `/tmp` passed `make check` with OMP_NUM_THREADS=1. Cleanup verified.
Peak child RSS was 132,196 KiB (129.1 MiB) including compilation.
Byte-for-byte regeneration and SHA256SUMS passed for all four JSONL files.
204 records cover 105 memory layouts, 57 collective schedules, 36 optimizer trajectories and 6 obstructions.
Ring and recursive replay had zero residual. Equal-payload ZeRO-3 traffic ratio is 3/2 for N ≥ 2.
Momentum and rational-root Adam passed 720 stage steps and 2,760 post-update rank-vector comparisons.
Binary32 and bfloat16 mixed orders diverged at 4 and 8 ranks. Fixed-point divergence was zero.
Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. All 397 mutations rejected in each mode.
Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F ran 252 cases and rejected 57 faults.
5,292 native rank vectors had zero differing bits. Checksum `e14ea08904a72505`.
Median CPU time over 7 × 1,024 simulations with 8 ranks and 2,048 elements per rank follows.
Ring with gather took 14.116 µs scalar, 9.146 µs AVX2 (1.54×) and 8.044 µs AVX-512F (1.75×).
Four batches with gather took 47.983 µs scalar, 20.998 µs AVX2 (2.29×) and 17.765 µs AVX-512F (2.70×).
`aletheia audit-check` PASS, including a separate three-mode safety and host hygiene scan.
24 tracked files. WEIGHTS=0. Zero host paths, secrets, internal IDs, vendor/model names, bare asserts or bytecode caches.
