# Integer Smith and Hermite certificates · 2026-12-11
[Foundation-0/integer-smith-hermite-nf-certs](https://github.com/Foundation-0/integer-smith-hermite-nf-certs) · public · Apache-2.0
Remote `main` matches local HEAD and the anonymous clone at `8ca544079339414900e48cbca4bed08657d5d7ae`.
Fresh clone `make check` PASS in 5.68 s with `OMP_NUM_THREADS=1` and peak RSS 134,788 KiB. Clean tree and clone removal confirmed.
Python PASS under `-I -B`, `-I -O -B`, `-I -B -W error`. Deterministic regeneration and both SHA-256 checks PASS.
95 Smith and 190 Hermite certificates, 21 full-rank square matrices, 206 positive divisors, 3,276,043 minor positions, zero discrepancies.
Direct Bareiss cross-check covered 21,340 subdeterminants. The 15×10 projective-plane boundary has factors 1⁹, 2 and free rank 5.
316 systems include 95 integer solutions, 133 rational solutions with Farkas obstructions and 88 left null witnesses.
Binary64 determinants yielded 1→0, 1→2 and 2→0. All three numerical ranks fell from 2 to 1.
2,083 exhaustive small matrices and 192-bit cases PASS. Rejected 39 malformed inputs, 3,933 Python mutations and 20 corrupt streams.
Strict C11, ASan and UBSan PASS. Rejected 40 input mutations, four output fault classes per backend and seven invalid edge cases.
2,558 native records in 100 batches (760 I, 95 S, 1,570 R, 133 F). Scalar, AVX2 and AVX-512F differed by zero bits.
`aletheia audit-check` PASS locally and on the clone. Extended scan PASS. WEIGHTS=0, zero leaks, bare asserts, bytecode caches or warnings.
Speedups over scalar use the fresh clone's five-sample medians for packed 128 × 12×12 batches including verdicts, excluding preflight.

| Kernel | AVX2 | AVX-512F |
| --- | ---: | ---: |
| Inverse identity | 3.62x | 5.66x |
| Smith product | 3.65x | 5.90x |
| Membership residual | 3.62x | 6.02x |
| Farkas pairings | 2.16x | 2.59x |
