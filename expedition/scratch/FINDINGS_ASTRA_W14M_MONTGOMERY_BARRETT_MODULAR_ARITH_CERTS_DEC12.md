# Montgomery and Barrett verification · 12 December 2026
[Public repository](https://github.com/Foundation-0/montgomery-barrett-modular-arith-certs) · Apache-2.0 · WEIGHTS=0
Remote main `d9f2caad03f56f9e621dd07115f33fd54cb2a435` matched the clean workspace and fresh anonymous clone.
`OMP_NUM_THREADS=1 make check` passed in both trees. The temporary clone was removed.
All three isolated modes verified 8 theorems, 6 counterexamples and 17 polynomial identities and regenerated both data files and SHA256SUMS byte for byte.
At T = RN the raw Montgomery quotient is N. The first failure is T = (R + 1)N, giving 2N.
Full Barrett gives r < 2N. Limb truncation gives r < 3N and needs two corrections on 3,265 of 867,520 exhaustive small inputs.
For N = 998244353, (N − 1)(N − 7) leaves 2N + 7 with truncation. Binary64 gives 0 for (N − 2)² mod N instead of 4.
Strict C11 and ASan/UBSan passed on 180,257 pairs, including 39 two-correction products and 8,274 sums requiring a 65th bit.
Scalar, AVX2 and AVX-512F each matched 442,449 result words and 15,147 extra tail words with 0 differing bits.
Mutations killed were 1,859/1,859 Python (20 arithmetic, 1,828 fields, 11 schema) and 9/9 native in each build, both 100%.
Anonymous-clone median process CPU times over 7 trials of 8,390,144 products per kernel follow in scalar, AVX2 and AVX-512F order.
- Montgomery took 9.235 ms, 3.343 ms (2.76×) and 2.043 ms (4.52×).
- Full Barrett took 15.511 ms, 6.011 ms (2.58×) and 4.190 ms (3.70×).
- Truncated Barrett took 49.754 ms, 8.270 ms (6.02×) and 5.817 ms (8.55×).
`aletheia audit-check` PASS in both trees, 3/3 scripts, 0 bare assertions, 0 warnings, 0 `__pycache__`, 0 leaks and 0 safety findings.
