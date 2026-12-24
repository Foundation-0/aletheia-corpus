# Periodic truss inverse design

[PR #33](https://github.com/aska-physical/optifab/pull/33) · `16abaa677cfa2dfd6728613e0de782c64f09bea1` · [verify](https://github.com/aska-physical/optifab/actions/runs/49016678341) · [verified bar](https://github.com/aska-physical/optifab/actions/runs/49016678922)
All arms converged on 120 held-out targets. Defects are maxima over every accepted step under 24 Haar rotations per target.

| Arm | Fail 2³ | Fail 4³ | Median J | Steps total (median/p95) | ΔJ path | Δθ path |
|---|---:|---:|---:|---:|---:|---:|
| Cartesian Γ | 21 | 76 | 0.0599506035 | 863 (7/11) | 1.221e−2 | 7.762e−1 |
| Gram Γ | 21 | 76 | 0.0599506033 | 850 (7/11) | 1.596e−16 | 1.110e−14 |
| Cartesian 4³ | 0 | 0 | 0.0600277317 | 1232 (10/17) | 2.495e−3 | 2.091e−1 |
| Gram 4³ | 0 | 0 | 0.0600277323 | 1220 (10/17.05) | 1.080e−14 | 7.125e−12 |

Both Γ screens missed 76/120. After Gram 2³ optimization, 55/120 designs had unstable π/2 modes. Gram gave no median iteration speedup.
Exact witness aᵢ=1, tᵢ=7/16 has 2³ inertia (24,0,0), 4³ (188,4,0) and λ=−1/16 at (π/2,π/2,π/2).
Gram 4³ released 120/120, false-stable 0/120, minimum λ=0.00223074. Exact ℚ LDLᵀ signs agreed with full NumPy eigensolves.
Paired ΔJ vs Cartesian Γ was +0.0000789097788 median, +0.000957592712 p95. Release covers the supported 4³ torus only.
C11 vs NumPy designs/s (ms/design) were 111899.6 (0.008937) vs 12430.0 (0.080451) for evaluation,
1014.4 (0.985782) vs 535.9 (1.866127) for optimization, 246.7 (4.052964) vs 205.7 (4.860404) with release.
Max random kernel error 8.89e−16 or less. Relative adjoint errors J 1.16e−10, Φ 8.03e−11.
Verifier, 44 tests × 3 isolated modes, strict C11 ASan/UBSan and benchmark passed in 31.29 s. Peak RSS 94,140 KiB (benchmark 52,292 KiB).
Safety audit passed with 0 leaks, host paths, bare assertions or caches, WEIGHTS=0. GitHub verification and verified bar passed.
