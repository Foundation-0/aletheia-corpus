# MXFP6 E3M2 and E2M3 verification · 12 December 2026
[Public repository](https://github.com/Moissanite-Labs/mxfp6-e3m2-e2m3-block-quant-certs) · Apache-2.0 · WEIGHTS=0
Remote main `267985ccf3b6827f497b241ad6327ad44eb4bcfb` matches the clean local branch and anonymous checkout.
The exact certificate verifies 10 theorems and 5 counterexamples in all three isolated modes. SHA256SUMS matches byte for byte.
The sharp errors 1/9 and 1/17 recur in each binade. The floor scale permits saturation at 31 and 63/8 respectively.
E3M2 preserves the full outlier block. E2M3 loses 31 entries there and gives fourfold lower MSE on the flat block.
Scalar, AVX2 and AVX-512F each had 0 differing bits across 128 codes, 8,192 quantised blocks and 16,384 packed dots.
All 16,777,216 four-code groups and 262,144 fixed inputs per format passed, including under ASan and UBSan.
Mutations killed were 18/18 Python and 23/23 native (100%). All 12/12 certificate alterations were rejected.
Packed dot speed-ups against scalar use seven-trial median CPU times from the anonymous clone with OMP_NUM_THREADS=1.
E3M2 measured 34.37 ns/block scalar, 7.62 AVX2 (4.51×) and 7.23 AVX-512F (4.75×).
E2M3 measured 32.63 ns/block scalar, 7.29 AVX2 (4.48×) and 7.04 AVX-512F (4.64×).
Anonymous `make check` passed. The temporary clone was removed.
`aletheia audit-check` PASS locally and in the clone with 0 bare assertions, 0 warnings, 0 __pycache__, 0 leaks and 0 safety findings.
