# Exact AQLM and VPTQ certificates · 12 December 2026
[Public repository](https://github.com/Moissanite-Labs/aqlm-vptq-vector-quant-codebook-certs) · Apache-2.0 · WEIGHTS=0
Remote `main` at `e7674be5c94f6b25a4795ebd9a4f48955edeabf6` matches the clean workspace and anonymous clone.
`OMP_NUM_THREADS=1 make check` passed locally and in the fresh anonymous clone, since removed.
7 exact theorems and 4 counterexamples passed in all three isolated modes with byte-identical regeneration and SHA256SUMS.
The 1×16 and 3×8 layouts cross at 1,036,288 groups. Greedy error 1/16 falls to 0 at beam width two.
All four-level scalar optima exceed the vector errors on the diagonal and finite uniform planar and four-dimensional samples.
Strict C11 and ASan/UBSan found 0 differing bits across scalar, AVX2 and AVX-512F for 1,115,284 groups and 2,121 book instances.
All injected mutations were killed, 22/22 Python and 9/9 native (100%).
Fresh clone speedups over scalar, AVX2 then AVX-512F, from seven single-thread CPU-time trials per median
- LUT-GEMV including setup, 2×8, 1,024 groups — 0.819× and 1.533×
- LUT-GEMV including setup, 2×8, 4,096 groups — 0.480× and 0.906×
- LUT-GEMV including setup, 1×16, 65,536 groups — 1.756× and 2.271×
- Nearest of 256 — 6.428× and 8.491×
- Nearest of 65,536 — 4.343× and 4.581×
`aletheia audit-check` PASS locally and in the anonymous clone. Both scripts passed all modes with 0 bare assertions, 0 warnings, 0 `__pycache__`, 0 leaks and 0 safety findings.
