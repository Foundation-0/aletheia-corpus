# Exact ternary quantisation and native verification
Public Apache-2.0 repository at https://github.com/Moissanite-Labs/bitnet-ternary-158bit-quant-certs
Remote `main` and anonymous clone matched `466d85033670f211bbb110628ce5c57ddb01430b`. WEIGHTS=0.
`OMP_NUM_THREADS=1 make check` passed locally and in a fresh anonymous clone. The temporary clone was removed.
All three isolated modes reproduced the certificates and SHA256SUMS byte for byte. 7 theorems and 5 counterexamples passed.
Scalar, AVX2 and AVX-512F agreed on 8,049 rows and 2,012,906 trits with 0 differing bits in optimised and ASan/UBSan runs.
Python killed 60/60 mutations. Native tests killed 40/40 (31 corrupt inputs and 9 source faults). Both covered all 13 illegal bytes.
Anonymous clone CPU-time medians used 7 trials of 12 matrices at 512 × 2,560, one thread. Speedups are relative to the corresponding scalar kernel.
- Unpack measured 1.73× with AVX2 and 3.58× with AVX-512F.
- GEMV measured 22.83× with AVX2 and 39.17× with AVX-512F.
- LUT4 measured 5.67× with AVX2 and 9.84× with AVX-512F.
`aletheia audit-check` passed locally and in the clone with 0 bare assertions, 0 warnings, 0 __pycache__ directories, 0 leaks and 0 safety findings.
