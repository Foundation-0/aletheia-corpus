# Optimizer conditioning certificates

[Public repository](https://github.com/Moissanite-Labs/optimizer-conditioning-certs) · Apache-2.0 · clean main
Verified remote commit `2ecc5a4b3f4f02748103518d06747ec2db4c9618`

- Python and C11 matched 528 records byte for byte (156 polar, 6 rounding, 36 Kronecker, 280 momentum, 50 sign).
- All 49 tests passed in each of the three isolated Python modes, plus scalar-only and sanitizer builds.
- Killed 122/122 targeted source mutations. Both verifiers rejected 586/586 distinct corrupt files.
- Cubic defect is (1−s²)²(4−s²)/4. The start 7/4 maps to −7/128 and converges to −1.
- From 5/2 signs alternate and magnitudes grow by at least 13/8 per step.
- Factored SPD curvature whitens to κ=1. For diag(7,1,1,7), singular values 8,6 give κ≥4 and the sharp minimum is 7.
- At m=1 and L=25 the GD and heavy-ball radii are 12/13 and 2/3. Nesterov energy ratio is at most 4/5.
- Heavy-ball with α=1/9 and β=4/9 cycles through (792,−2208,2592)/1225. GD with α=3/L has multiplier −2.
- From diag(1.7320508,2⁻¹⁶), bf16 stabilizes at (−1,255/256), fp32 at (0,1). Exact limit is (1,1).
- Input rounding made Kronecker factors singular or shifted a preconditioned eigenvalue to 3/4.
- Q10 scalar, AVX2 and AVX-512F matched the integer oracle with zero differing bits.
- Reference AVX-512F speedups over scalar C were 5.679× spectral, 5.467× dense and 5.043× Lion.
- Corresponding speedups over Python were 1424.75×, 500.23× and 636.70×.
- Peak RSS was 37.58 MiB for the reference benchmark and 131.73 MiB for the largest clean-check child process.
- Single-threaded with OMP_NUM_THREADS=1 and WEIGHTS=0. Clean-clone make check and fixture regeneration passed.
- audit-check PASS on 32 files, with zero leaks, bare assertions or bytecode caches. Extended audit passed 8/8 scripts.
- SHA256SUMS verified all 31 other tracked files.
