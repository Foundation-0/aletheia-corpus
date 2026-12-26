# Speculative tree certificates

- [Public repository](https://github.com/Moissanite-Labs/speculative-tree-certs) · main · Apache-2.0
- Commit `3c00fd2bcc099d88711c7673296e2f7ba87ada36` matches remote HEAD.
- 300 unique records span 228 couplings, 35 chains, 16 allocations, 16 attention trees and 5 obstructions.
- All 228 marginals equal the target exactly. Acceptance equals 1 − TV, including equal and disjoint laws.
- All chain recurrences agree. Exhaustive selection checks cover 2,895 budgets on 154 trees.
- 71 paths and 245 positions match sequential attention. All 151 prefix rollbacks and continuations agree.
- 273 closed subsets match fresh slots. 579 invalid subsets are rejected.
- Omitting normalization leaves 3/4 mass. A stale sibling changes the next score from 4 to 1977121/399035.
- Switching to greedy reduces yield from 26821/10000 at depth two to 203/125 at depth three.
- Rounded residual complements are −1/8388608 in binary32 and −1/128 in bf16.
- 25 unit tests pass per mode. All 112 mutants killed and 2,690 corrupt records rejected.
- Scalar, AVX2, AVX-512F and auto agree bitwise on 459 mass rows, 5,231 decisions and 162 trees.
- 1,908 enumerated draws and 4 wide draws pass. 302 mask flips and 31 invalid calls rejected.

## Fastest SIMD paths compared with scalar C and Python integer loops, respectively

- AVX2 mass calculation 1.984× and 373.58×
- AVX2 acceptance decisions 1.931× and 343.47×
- AVX-512F mask verification 2.942× and 621.44×

- Peak process RSS was 142,428 KiB for verification including compilation and 47,424 KiB for benchmarks.
- Single thread, WEIGHTS=0. Strict C11, ASan, UBSan and all 21 manifest entries pass.
- audit-check PASS on 22 files. R4 passed 13/13 files in all three modes with identical stdout.
- Scope is disjoint continuation events and two-layer rational attention. Timings measure kernels only.
