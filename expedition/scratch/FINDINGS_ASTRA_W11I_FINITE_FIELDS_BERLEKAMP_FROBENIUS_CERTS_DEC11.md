# Finite-field verification · 11 December 2026
[Foundation-0/finite-fields-berlekamp-frobenius-certs](https://github.com/Foundation-0/finite-fields-berlekamp-frobenius-certs) · public · Apache-2.0
Remote `main` = `0a9cec89108043116ff16ba0089ec4b7c42015b6` · clean local and public checkouts
Unauthenticated clone in `/tmp` matched HEAD. `make check` PASS in 15.59 s, peak RSS 71,660 KiB, OMP_NUM_THREADS=1. Clone removed.
Deterministic regeneration and both SHA-256 manifests PASS. Root manifest digest `105eede0ae758482390f1e9f6eb8296e3546135feaed72f2be19e533b175d520`.
23 fields, 4,317 monics, 767 irreducibles, 767 full-period necklaces, 365 primitive polynomials. Zero count discrepancies or residuals across 4,340 product coefficients.
4,294 nonzero logs and inverses, 4,317 trace/norm pairs, 2,522,969 ordered Frobenius pairs and 92 automorphisms verified.
107 stored Q matrices (20 products, 58 cyclotomic, 12 repeated, 17 inseparable), total nullity 197, 292 factors with multiplicity.
Berlekamp grid PASS on all 4,317 monics, 2,721 squarefree, total nullity 9,328, 12,465 factors with multiplicity. All certified factor divisions were exact.
Five non-prime-power obstructions, six composite defects and four prime binomial and characteristic-zero checks PASS.
Python PASS in `-I -B`, `-I -O -B`, `-I -B -W error`. Rejected 34,988 Python mutations, 1,343 C faults and nine malformed streams.
Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F agree on 1,398,100 binary pairs at both widths, squares, inverses, trace/norm and 197 vectors per kernel orientation. Zero differing bits.
`aletheia audit-check` PASS, extended safety scan and script replay PASS. WEIGHTS=0. Zero bare asserts, caches, leaks, host paths, internal IDs or vendor names.
Kernel timings from the public clone use the median of seven batches and give local speedups relative to scalar.

| Workload | Scalar ms | AVX2 | AVX-512F |
|---|---:|---:|---:|
| Binary product, 32-bit | 9.659 | 6.95× | 13.51× |
| Binary product, 64-bit | 9.581 | 3.50× | 6.65× |
| Trace and norm | 6.884 | 4.55× | 7.95× |
| Matrix-vector product | 7.499 | 5.81× | 10.88× |
