# Normalisation certificates · 12 December 2026

- [Public repository](https://github.com/Moissanite-Labs/batchnorm-layernorm-groupnorm-invariance-certs) · Apache-2.0 · WEIGHTS=0
- Remote main `4cbb7cc305f85061a03205fb2766e4f93dce60a7`
- Verified 13 theorems and 8 counterexamples (geometry 9/3, batch 3/3, cancellation 1/2).
- Both binary16 and binary32 yield −8 for the naïve variance, against 11/16 for centred and Welford.
- Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check` and was removed. All three isolated modes and SHA256SUMS matched.
- Strict C11, ASan and UBSan passed. Scalar, AVX2 and AVX-512F matched on 4,096 tensors and 99,291 blocks with 0 differing bits in 2,692,866,816 comparisons.
- Killed 623/623 Python mutations (614 values and 9 source edits) and 18/18 native source mutations, 100% in both suites.
- Anonymous clone, seven-trial process CPU medians for 16,384 block pairs of length 1,024, excluding packing
  - Scalar 58,884 µs · AVX2 16,322 µs (3.608×) · AVX-512F 10,521 µs (5.597×)
- `aletheia audit-check` PASS locally and in the clone, 3/3 scripts, 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks, 0 safety findings.
