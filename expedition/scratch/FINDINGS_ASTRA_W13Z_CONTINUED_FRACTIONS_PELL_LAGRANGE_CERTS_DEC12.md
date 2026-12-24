# Continued fractions and Pell certificates · 12 December 2026
[Public repository](https://github.com/Foundation-0/continued-fractions-pell-lagrange-certs) · Apache-2.0 · WEIGHTS=0
Remote main `9ab2148114a39de6e638940711bf6f2baf48b5ca`
- All 110 non-squares from 2 to 120 have certified minimal periods and palindromic prefixes. All 5,280 convergents pass the recurrence, determinant, coprimality, bracketing and norm bounds.
- Lagrange verification covers 5,170 adjacent pairs and 55,738 direct competitor comparisons. Hurwitz checks cover 5,060 triples and 128 Cassini enclosures.
- Pell gives 110 positive and 24 negative fundamental solutions, 86 negative exclusions, 5,170 composition identities and 880 unit powers.
- The prime obstruction accounts for 76 exclusions across 89 radicand–prime pairs. Of 10 counterexamples to its converse, only D=34 survives the additional test modulo four. Its period is 4.
- At D=61 binary64 loses +1. The adjacent numerators give distinct residuals at the fundamental solution and collide at its square.
- Anonymous clone passed `OMP_NUM_THREADS=1 make check` in all three interpreter modes with byte-identical regeneration and SHA256SUMS. Temporary clone removed.
- Scalar, AVX2 and AVX-512F each matched 5,222 rows of 384 bits with zero differing bits, including 2,202 unit norms. ASan and UBSan passed.
- All mutations killed, 12/12 Python and 14/14 native in each of the optimised and sanitised builds.
- Seven-trial CPU medians in the clone were 2.571 ns/row scalar, 2.189 AVX2 (1.174×) and 1.753 AVX-512F (1.467×).
- `aletheia audit-check` PASS locally and in the clone, 3/3 scripts passed, 0 bare assertions, 0 warnings, 0 `__pycache__`, 0 leaks and 0 safety findings.
