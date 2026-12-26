# Multipole and radiation certificates · 11 December 2026

- [Public repository](https://github.com/aska-physical/electrodynamics-multipole-larmor-certs) · Apache-2.0 · clean main
- Remote commit `6c10062e3f597ef0c0ad5c53467275df0573a0eb` matched local HEAD and the anonymous HTTPS clone.
- Fresh clone in /tmp passed `make check` with OMP_NUM_THREADS=1 in 13.246 s, peak child RSS 163,880 KiB. Clone removed.
- Regeneration produced no diff across 4 JSONL tables, 292 records and SHA256SUMS.
- SHA256SUMS digest `05ea66a096babe1a2459b5bd7fab241f8b9c848cb31f8b49df104aa7098b04ca` (SHA-256).
- 339 sources, 66 distributions, 132 origin evaluations, 5,280 ordered entries. Traces, symmetry and shifts through rank 3 passed.
- 10 Laplacians and 25 Legendre inner products passed. Dipole mean 2/3 and axial quadrupole integral 4/15.
- 44 relativistic integrals, 220 power ratios, 2 moving quadrupoles, 3 self-force cases and 2 binary32 cancellation witnesses passed.
- Python PASS in all three modes `-I -B`, `-I -O -B`, `-I -B -W error`. Exact identity residuals were zero.
- Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F agreed on 8,195 eight-charge rows and 31,920 power rows with zero differing bits.
- Rejected 235 Python mutations, 603 native corruptions and 9 source mutations.
- Aletheia audit-check PASS, 16 files, 3/3 scripts passed the extended audit. WEIGHTS=0. No leaks, host paths, internal IDs, vendor names, bare assertions or caches.
- Fresh-clone benchmark used one pinned CPU, warm caches and seven rotating trials. Times are median ns/row, speedups relative to scalar.
- Quadrupole scalar 50.056, AVX2 15.378 (3.255×), AVX-512F 8.175 (6.123×).
- Liénard scalar 2.350, AVX2 0.910 (2.582×), AVX-512F 0.968 (2.428×).
