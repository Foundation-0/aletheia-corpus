# Hertz contact and wear verification
- [Public Apache-2.0 repository](https://github.com/aska-physical/tribology-hertz-contact-wear-certs) · WEIGHTS=0
- Remote main `6246358722869f9cade0f1b855de82d255429664`
- 15 theorem certificates and 8 counterexamples verified with integers and fractions.
- All three isolated modes reproduced the certificates and SHA256SUMS byte for byte.
- Strict C11, ASan and UBSan passed. All 8,203 rows × 19 words matched the oracle on all three paths with 0 differing bits.
- Python killed 326/326 mutations (23 source changes and 303 evidence changes). Native killed 30/30 (10 faults × 3 paths).
- Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check` and was removed.
- Seven-trial median process CPU time per 2,099,968 rows was 14,734 µs scalar, 9,841 µs AVX2 (1.50×) and 10,585 µs AVX-512F (1.39×).
- `aletheia audit-check` PASS on both trees, 5/5 scripts, 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks and 0 safety findings.
