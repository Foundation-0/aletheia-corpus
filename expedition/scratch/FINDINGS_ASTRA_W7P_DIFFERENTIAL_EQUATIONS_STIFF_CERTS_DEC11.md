# Stiff ODE stability certificates

- [Public repository](https://github.com/Foundation-0/differential-equations-stiff-certs) · Apache-2.0 · clean local and remote main
- Commit `1341add0df28d1372ebca3c4fac08379b815c4ac`
- Verified 25 records comprising 10 tableaux, 8 step examples, 4 BDF formulas, 1 barrier and 2 binary32 solves.
- All 25 tests passed in each of three isolated Python modes, 75 executions. A scalar-only clean checkout also passed.
- Killed 152/152 source mutations (88 entries, 30 degree declarations, 34 formulas). Rejected 1,213/1,213 distinct corruptions.
- Python and C11 agree on eight Butcher moments per method, Padé pairs, exponential defects through degree 8 and stability classifications.
- Hurwitz minors and E(y) certify six A-stable methods. E is y² for backward Euler, 0 for trapezoidal and y⁴/36 for Radau IIA.
- Backward Euler, Radau IIA and both Lobatto IIIC entries are L-stable. Five methods have exact PSD factors, including Gauss and Radau.
- At z = −100, Euler and RK4 amplify by −99 and 4,004,901. Backward Euler and Radau give 1/101 and −97/5203.
- At z = −1000, Crank–Nicolson alternates with factor −499/501. Its stiff limit is −1.
- BDF1/2 are zero-stable and A-stable. BDF3 violates A-stability. The second barrier bounds A-stable multistep order by two.
- BDF7 has one root in the disk centered at (76805 + 1019329i)/10⁶ of radius 10⁻⁶, with modulus above 15927/15625.
- At stiffness ratio 10⁸, binary32 produces a singular solve at h = 1 and 25% slow-mode error at h = 1/2.
- Scalar, AVX2, AVX-512F and auto matched 840,520 state/history words and 35,700 signed margins per mode with zero bit differences.
- For 32,768 modes × 128 steps, AVX2 reached 2.68–4.16× and AVX-512F 5.15–8.08× scalar. One-step SIMD reached 0.53–0.57×.
- RK4 margin speedups were 3.03× and 3.16×. Timings are medians of seven single-thread CPU measurements.
- Strict C11, ASan and UBSan passed. Clean make test peak child RSS was 144,472 KiB. OMP_NUM_THREADS=1 and WEIGHTS=0.
- SHA256SUMS verified all 22 other tracked files. Both audit-check variants passed, including 8/8 scripts with identical stdout across modes.
