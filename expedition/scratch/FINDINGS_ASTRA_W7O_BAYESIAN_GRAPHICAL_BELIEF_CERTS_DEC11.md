# Bayesian graphical belief certificates

- [Public repository](https://github.com/Foundation-0/bayesian-graphical-belief-certs) on `main`, Apache-2.0. Clean local tree and verified public clone.
- Commit `69059deaae0c7600f7a8ce1f4c9a0c95c695d145`
- 38 records cover 20 inference cases, 5 trees, 8 positive Markov graphs and 5 obstructions.
- 40 unit tests passed. All 13 Python files passed three isolated modes on Python 3.12 and 3.14.
- Killed 124/124 targeted source mutations and rejected 612/612 distinct corruptions.
- VE agreed with enumeration in 476 calls across 72 order runs. Every partition and singleton residual was zero.
- All 20 junction trees passed running intersection, separator consistency and the partition quotient. C verified 666 table entries and 228 singleton entries over 1,548 compatible states.
- Tree BP completed in 11, 8, 5, 5 and 5 diameter rounds. Exhaustive checks covered 432 states and rejected the forged MAP.
- Hammersley–Clifford reconstruction passed 5,501 separations and 948,172 identities. The zero-support cycle passed 32 identities but excluded 0001 despite positive edge projections.
- Loopy BP gave 4/5 versus 1037/1297, a gap of 3/6485. Broken running intersection preserved local calibration but gave Z = 2333 instead of 1297.
- At step 25 binary32 lost all mass and normalization gave NaN. Exact Z at step 60 was 2^-360. Rescaled smoothing error peaked at 2^-24.
- C11 passed 525 kernel cases (399 exhaustive), 4,653 updates and 69,517 integers per path with zero differing bits. Both C drivers rejected all 14 invalid inputs combined.
- Single-thread 64×256 benchmark speedups over scalar for sum-product, max-product and max-sum were 2.40×, 1.27×, 1.73× on AVX2 and 3.06×, 2.27×, 3.15× on AVX-512F.
- Clean build peak RSS was 147,844 KiB per process and 155,064 KiB sampled across the process tree. OMP_NUM_THREADS=1 and WEIGHTS=0.
- Address and undefined behavior sanitizers passed. SHA256SUMS verified all 25 other tracked files. Aletheia audit-check PASS, 13/13 parity checks and zero hygiene findings.
