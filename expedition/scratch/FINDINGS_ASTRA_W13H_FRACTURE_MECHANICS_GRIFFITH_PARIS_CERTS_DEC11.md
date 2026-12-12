# Fracture mechanics verification receipt

- https://github.com/aska-physical/fracture-mechanics-griffith-paris-certs
- Remote main `3657fe6b4efe906419d7b9cc2889cdc4dcbe9a83` · public · Apache-2.0 · WEIGHTS=0
- Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check`. The temporary clone was removed.
- 10 theorems including the π enclosure and 6 counterexamples verified in all three strict modes. SHA256SUMS and certificate regeneration matched byte for byte.
- All 169 single-field alterations rejected. Python mutations killed 21/21 and native mutations killed 12/12 (100% each).
- Scalar, AVX2 and AVX-512F matched the rational oracle on 16,387 inspections with 0 differing bits in both optimised and ASan/UBSan builds.
- Seven-trial CPU-time medians for 16,777,216 records per trial, excluding I/O, were 76.223 ms scalar, 16.836 ms AVX2 (4.527×) and 12.317 ms AVX-512F (6.188×).
- `aletheia audit-check` PASS on both trees with 0 bare assertions, 0 warnings, 0 caches, 0 leaks and 0 safety findings.
- The small-zone cut-off is illustrative. Through-wall stability alone cannot establish leak detection. At a finite endpoint, halving the initial flaw more than doubles the m = 4 life.
