# Orthogonal merge certificates

- Public [repository](https://github.com/Moissanite-Labs/orthogonal-merge-certs) on main, Apache-2.0, WEIGHTS=0.
- Commit `e007af6c3f57c6e369ec04ec6a147c02e477b1fb` verified in a fresh anonymous clone.
- 52 records verified. 12 group, 12 pair, 12 polar, 3 boundary, 3 deep products, 10 Q30.
- 43/43 unit tests per mode. Scalar-only build passed the 13 native suite tests again.
- 150/150 source mutants killed (106 rational, 44 fixed). 2,609/2,609 corrupt records rejected.
- Holonomy covered 6 commuting pairs and 6 obstructions. SO(3) quarter turns gave ‖H‖²_F = 6 and gap² = 8/3.
- Commuting parameters 1/2 and 1/3 composed to 1 with averaging gap² = 196/169.
- Procrustes certified 6 optima and 6 strict improvements. Indefinite score 1 → 5 with vᵀSv = −2, asymmetric 5 → 187/37.
- Rational Gram, determinant and squared-norm errors were zero at depths 200, 300 and 500.
- At 500, binary64 Gram error ‖PᵀP−I‖_F = 4.08224e−14, det−1 = −2.88658e−14, Δ‖Px‖² = −7.21201e−13.
- Q30 matched at every step, with c²+s²−2⁶⁰ = −3,188,481,670 at 500. Quantization changes norms.
- 648 comparisons across 81 dimensions, scalar, AVX2, AVX-512F and auto gave 0 differing bits. 8,704/8,704 bit flips rejected.
- Single-thread benchmark, 32,771 blocks. AVX-512F apply 2,220.12× Python and 4.45× scalar, fuse 2,027.42× and 5.51×.
- Peak benchmark RSS 35.74 MiB. Clean make check peak child RSS 139,308 KiB including compilation.
- audit-check PASS. Extended R4 audit passed 13/13 Python files in all 3 modes with identical stdout.
- SHA256SUMS verified all 22 other tracked files. Clean working tree, zero leaks, bare assertions or cache directories.
