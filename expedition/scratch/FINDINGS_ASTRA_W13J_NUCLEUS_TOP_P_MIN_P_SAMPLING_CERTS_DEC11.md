# Exact decoding filter verification receipt
[Public repository](https://github.com/Moissanite-Labs/nucleus-top-p-min-p-sampling-certs) · Apache-2.0 · WEIGHTS=0
Remote main `4670f305fc842eb74b01606130b59e46064418fb` matched the clean local and anonymous checkouts.
Verified 11 theorems and 9 counterexamples across 1,165 exact certificate records, including both binary32 crossing errors.
Min-p preserves the law when splitting rejected tails. Exact grid frequencies require aligned interval boundaries.
Local and anonymous `OMP_NUM_THREADS=1 make check` passed all three isolated modes, byte regeneration, SHA256SUMS, strict C11, ASan and UBSan. Temporary clone removed.
Scalar, AVX2 and AVX-512F had 0 differing bits across 2,116,788 results on 8,963 cases. All 128,112 rational cross-checks matched.
Python killed 2,178/2,178 mutations (2,160 field changes and 18 source edits). Native killed 18/18 compiled edits. Both achieved 100%.
Anonymous seven-trial combined CPU medians over 1,024 queries on 32,768 tokens were 27,767.58 ns/query scalar, 4,004.88 AVX2 (6.93×), 3,608.40 AVX-512F (7.70×).
AVX2 and AVX-512F speedups were 11.49× and 9.41× for Top-p, 3.37× and 5.48× for Min-p, 7.34× and 7.55× for mass, 9.31× and 8.73× for inverse CDF.
`aletheia audit-check` PASS in both checkouts, 6/6 scripts in three modes, 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks and 0 safety findings.
