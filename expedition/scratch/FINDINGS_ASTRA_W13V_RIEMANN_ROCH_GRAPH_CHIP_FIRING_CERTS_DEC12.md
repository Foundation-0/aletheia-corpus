# Graph Riemann–Roch and chip-firing verification · 12 December 2026
[Public repository](https://github.com/Foundation-0/riemann-roch-graph-chip-firing-certs) · Apache-2.0 · WEIGHTS=0
Remote main `94e45f6224bbc6e03d82842bca690c2e898dcb45` matches the clean local tree and anonymous checkout.
The 18 graphs give 271 Riemann–Roch identities, 542 ranks, 12,882 winning scripts, 542 blockers and 77 Clifford pairs.
All 2,237 classes at degree g win. At g−1 there are 813 losing classes. The corpus includes 93 explicit orientation obstructions.
The 4,751 certified native cases include 4,571 complete burns and 180 stalled burns.
A further 647 small multigraphs give 10,244 signed reductions and 3,908 independent lattice rank checks.
Two counterexamples show a period-two greedy debt cycle and binary32 recovery leaving (−1,1,0) instead of zero.
All injected mutations were killed (100%) across 17,393/17,393 certificate corruptions, 9/9 Python source changes and 18/18 native changes.
Strict C11 and ASan/UBSan passed. Scalar, AVX2 and AVX-512F differed by 0 bits on 29,391 scripts per build.
Anonymous seven-trial CPU medians for 76,800 scripts per trial were 38,632 µs scalar, 10,051 µs AVX2 (3.84×) and 8,291 µs AVX-512F (4.66×).
Local and anonymous `OMP_NUM_THREADS=1 make check` passed all three Python modes and byte-exact SHA256SUMS regeneration. The temporary clone was removed.
`aletheia audit-check` PASS on 27 files with 2/2 scripts identical across modes, 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks and 0 safety findings.
