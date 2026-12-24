# Winograd and Strassen verification · 12 December 2026
- [Public repository](https://github.com/Moissanite-Labs/winograd-strassen-fast-conv-matmul-certs) · Apache-2.0 · WEIGHTS=0
- Remote main `28168c57347cd5553e5343b45c5f4328e3ca598f` matches the clean workspace and anonymous clone.
- 9 theorems cover 6 minimal filtering identities (26,736 coefficients), Vandermonde growth, the ordered Strassen identity and recursive product counts.
- 3 counterexamples show a scalar-invisible swap, binary16 filtering changing 1 to −32 and binary32 Strassen losing the lower-right block.
- Anonymous clone passed `OMP_NUM_THREADS=1 make check` in all three proof modes with byte-identical certificates and SHA256SUMS. Temporary clone removed.
- Optimised and ASan/UBSan C11 builds gave 0 differing bits against both references across 8,192 cases per operation per path.
- Killed 28/28 Python mutations (16 source, 12 certificate) and 24/24 native mutations (8 per path), 52/52 overall.
- Seven-trial CPU-time medians in ns per case from the anonymous clone, with speedups relative to scalar.

| Kernel | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| F(2,3) | 2.553 | 0.485 (5.26×) | 0.257 (9.92×) |
| F(2×2,3×3) | 15.562 | 2.785 (5.59×) | 1.736 (8.97×) |
| Strassen 2×2 blocks | 56.029 | 9.831 (5.70×) | 6.484 (8.64×) |

`aletheia audit-check` PASS · 4/4 scripts passed all modes · 0 bare assertions, warnings, bytecode caches, leaks or safety findings.
