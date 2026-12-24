# Quantum scattering transfer certificates — verification receipt
[Public repository](https://github.com/aska-physical/quantum-scattering-transfer-certs) · Apache-2.0 · main
Remote commit `ef2716c1992da7922886cae4aefc2b7ab9d5a040` matches the clean local checkout and anonymous clone.

- PASS for 150 scattering stacks, 4 flux-normalized steps and 30 paired cavity tests. All exact residuals were zero.
- PASS for 37 cells (17 pass, 12 gap, 8 edge), 370 stored powers, 1,184 direct powers and 108 perfect Bloch transmissions.
- PASS for 256 deep prefixes in both exact and rounded arithmetic. Transfer overflow first occurred at layers 39 (binary32) and 54 (binary64).
- Maximum star flux errors were 2.92e-7 and 2.58e-16. Transmission rounded to zero at layers 45–46 and 57 respectively.
- PASS for 4,950 matrix products and 2,376 Bloch checks. Scalar, AVX2 and AVX-512F differed by zero bits.
- All 324 injected mutations were detected (150 exact Python, 12 floating-point Python, 162 C).
- All three scripts passed `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. Regeneration and SHA-256 checks passed.
- Strict C11, ASan and UBSan passed on all three backends.
- `aletheia audit-check` PASS. Extended audit passed 3/3 scripts. WEIGHTS=0. No leaks, host paths, internal IDs, vendor names, bare asserts or bytecode.
- Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check` in 7.67 s with peak child RSS 153,656 KiB. The temporary clone was removed.

Fresh-clone benchmark medians over seven samples, relative to scalar on this host

| Kernel | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| Product and determinant | 11.786 ns/row | 3.60× | 5.58× |
| Degree-8 Bloch and discriminant | 4.588 ns/row | 3.98× | 7.11× |
