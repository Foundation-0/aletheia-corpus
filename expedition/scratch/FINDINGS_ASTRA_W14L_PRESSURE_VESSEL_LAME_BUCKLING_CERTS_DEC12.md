# Lamé pressure vessels and column buckling · 12 December 2026
[Public repository](https://github.com/aska-physical/pressure-vessel-lame-buckling-certs) · Apache-2.0 · WEIGHTS=0
Remote `main` at `a8cfbae64fb8cbc74d73bbe7b5ae81c0aa325442`.
Verified 10 theorems and 6 counterexamples using exact arithmetic.
The bore hoop correction is pᵢb/(a+b) for zero external pressure. The case (a,b,pᵢ) = (1,2,3) gives 2.
At t/a = 1/10000 the naïve binary32 denominator is 980480. The factored and exact values are 980049.
Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check` in all three proof modes with byte-identical evidence and SHA256SUMS. Clone removed.
Strict C11, ASan and UBSan passed. Scalar, AVX2 and AVX-512F differed by 0 bits across 8195 vessels and 8195 columns.
Killed 27/27 Python and 24/24 native mutations (100%). Rejected 373/373 certificate corruptions and 17/17 invalid native designs.
Seven-trial CPU-time medians from the anonymous clone, 8391680 designs per trial and path.
Vessels took 26204 µs scalar, 10794 µs AVX2 (2.43×) and 10948 µs AVX-512F (2.39×).
Columns took 11437 µs scalar, 5839 µs AVX2 (1.96×) and 5272 µs AVX-512F (2.17×).
`aletheia audit-check` PASS locally and in the clone, 4/4 scripts, 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks, 0 safety findings.
