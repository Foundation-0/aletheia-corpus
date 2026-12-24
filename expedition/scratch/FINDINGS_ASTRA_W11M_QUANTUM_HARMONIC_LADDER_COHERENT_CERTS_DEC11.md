# Quantum harmonic ladder verification · 2026-12-11
[Public repository](https://github.com/aska-physical/quantum-harmonic-ladder-coherent-certs) · Apache-2.0 · clean main
Remote SHA `bbbd34b4a2a876ddbbe32b327df0f3260d8d9b3b` matched local HEAD and anonymous clone.
- 971 records in 9 JSONL files. SHA256SUMS passed and regeneration produced no diff.
- 64 interior levels plus symbolic n. Vacuum energy 1/2, uncertainty slack n(n+1).
- 31 truncations (d=2..32). Trace zero, top entry 1−d, defect −d.
- 21 Hermite polynomials, 289 ordered Gaussian pairs, zero exact residuals.
- 4 binary32 witnesses. H16 and H20 reversed sign at relative errors 479.49 and 1149.97. Two overflows.
- 164 distributions (66 coherent, 66 thermal, 32 Fock), 66 squeezes, 200 mixtures (134 defects), 132 impossible pairs.
- Python PASS under `-I -B`, `-I -O -B` and `-I -B -W error`. Rejected 62 field, 19 storage, 6 domain and 3 native-output faults.
- Strict C11 and ASan + UBSan PASS. Scalar, AVX2 and AVX-512F agreed bitwise with the reference.
- 2,473 native rows (1,418 Hermite, 31 trace, 1,024 squeeze). All 1,424,448 single-bit faults rejected.
- Anonymous clone `make check` PASS with OMP_NUM_THREADS=1 in 2.760 s. Peak child RSS 143,768 KiB. Clone removed.
- Clone benchmark medians over 7 samples of 1,024 sweeps, measured on this host.
- Scalar 2.977 ns/row, AVX2 2.291 ns/row (1.299×), AVX-512F 1.520 ns/row (1.958×).
- `aletheia audit-check` PASS across 26 files. WEIGHTS=0. Zero leaks, bare asserts, bytecode, warnings or internal IDs.
