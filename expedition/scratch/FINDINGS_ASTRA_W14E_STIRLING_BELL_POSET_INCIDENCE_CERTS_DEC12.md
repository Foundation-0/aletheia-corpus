# Stirling, Bell and incidence certificates · 12 December 2026
[Public Apache-2.0 repository](https://github.com/Foundation-0/stirling-bell-poset-incidence-certs) · WEIGHTS=0
Remote main `8fd797ad8fcfe910aab726de38d18f4928a6b314` matches the clean local branch.
- All 26 rows of s, c and S give 702 inverse entries and 2,028 evaluations of 78 polynomial identities.
- The 600 strict log-concavity and 600 strict Newton checks pass. All 44 matched-sum valleys violate both and unimodality.
- The 26 Bell numbers give 78 prime congruences and 3 failures at n=1 modulo 4, 6 and 9.
- Six partition and six Boolean lattices give 2,905 and 1,092 intervals, 12 endpoints and 99,256 entries in 24 products.
- All 3 exact sums vanish. At (20,1) the peak is 668,609,730,341,153,280 and binary64 gives −16. At (20,3) and (22,1) it gives 2,732 and −14,337.
- Anonymous clone `OMP_NUM_THREADS=1 make check` passed all 3 isolated modes, byte regeneration, SHA-256, C11, ASan and UBSan. The clone was removed.
- Scalar, AVX2 and AVX-512F matched the oracle on 497,104 words each with 0 differing bits across 2,496 Stirling, 3,232 incidence and 4,608 Bell rows plus stress cases.
- Mutation kills were 168/168 Python, 1,055/1,055 native inputs per path in each build and 9/9 compiled kernel faults (100%).
- Seven-trial CPU-time medians in the clone gave these speedups over scalar, in AVX2 then AVX-512F order.
- Triangular products 2.80× and 4.03×, Touchard 3.11× and 2.35×, Harper 9.26× and 11.44×.
- `aletheia audit-check` PASS on 26 files, 4/4 scripts across three modes, 0 bare assertions, warnings, caches, leaks or safety findings.
