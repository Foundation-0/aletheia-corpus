# Spectral graph and expander certificates · 2026-12-11
[Public repository](https://github.com/Foundation-0/spectral-graph-expander-certs) · Apache-2.0 · main
Remote SHA `9045bfaadcb85dbc65b2b594a451508917f4c293` matches local HEAD and the anonymous clone.
Fresh public clone in /tmp passed `make check` in 14.04 s at OMP_NUM_THREADS=1, peak RSS 144,980 KiB.
Clean working tree, full git fsck passed, temporary clone removed.
All 3 data files matched SHA256SUMS. Regeneration reproduced the data and results byte for byte.
22 graphs, 18 Ramanujan, 4 strict Rayleigh obstructions. Q4–Q6 pass and Q7 fails with 25 > 24.
176 even and 176 shifted moments, 576 tree counts and 791 polynomial tests passed.
All-pairs mixing certified on 22 graphs, 3,655,294 direct extrema, 11 equalities and 4 envelope failures.
22 exact conductance minima, 16 exhaustive and 6 structural. Both Cheeger–Buser bounds passed.
132 lazy steps and 6 period-two witnesses passed. Binary32 and binary64 exceeded 15.999 vs deflated 14.
Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. No warnings or bare assertions.
Strict C11 release and ASan + UBSan PASS, scalar/AVX2/AVX-512F, dense/CSR, 1,609,074 int64 checks, 0 differing bits.
Rejected 150 graph/fixture mutations, 24 drift mutations and 104 native faults per applicable run.
Median speedups over scalar on the fresh clone, n=128, d=8, 128 columns, 7 batches per kernel.
Order is dense A⁴, CSR A⁴, CSR Rayleigh + norm, CSR cuts, CSR lazy⁴.
AVX2 measured 2.00×, 3.12×, 2.42×, 3.43×, 3.88×.
AVX-512F measured 2.88×, 3.92×, 3.16×, 3.11×, 4.25×.
`aletheia audit-check` PASS, extended audit PASS on all 3 scripts. WEIGHTS=0, caches=0, leaks=0, safety findings=0.
