# Plasma certificate verification · 2026-12-11
[Public repository](https://github.com/aska-physical/plasma-debye-langmuir-landau-certs) · Apache-2.0 · clean `main`
Remote commit `c64678046b061825fb1c9ef55e53873d0ec61fb5` matches the local checkout and anonymous clone.

- Local and fresh public `make check` PASS with `OMP_NUM_THREADS=1`. Temporary clone removed.
- Public build and tests took 20.79 s. Peak RSS was 145,792 KiB (largest child).
- Byte regeneration and all three SHA-256 checks PASS for 516 JSONL certificates.
- 126 screened rings, 826 sites and positive pivots, 108 line solutions, 126 Coulomb obstructions.
- 192 plasma rows include 72 propagating, 24 cutoff and 96 evanescent cases. 63 magnetic rows check ion coupling.
- 126 beam rows include 63 unstable, 42 stable, 3 marginal and 18 zero-shift cases. 9 binary32 witnesses.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. Each rejected 20,088 mutations and checked 497 native records.
- Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F each verified 240 point sources, 1 dense ring and 4,502 wave rows.
- Zero differing bits. Each backend detected 1,504 corruptions. All 24 input guard tests passed.
- Public clone medians over 9 rounds of 20,000 calls on 256 elements, excluding validation.
- Stencil speedups over scalar were 3.08× for AVX2 and 3.90× for AVX-512F (1.001, 0.325, 0.257 ns/site).
- Wave speedups were 3.63× for AVX2 and 4.53× for AVX-512F (3.443, 0.948, 0.760 ns/row).
- `aletheia audit-check` PASS including extended script and safety checks. WEIGHTS=0. Zero leaks, bare asserts, caches or warnings.
