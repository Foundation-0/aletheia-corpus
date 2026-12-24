# Discrete Kalman and Riccati verification · 2026-12-11
[Public Apache-2.0 repository](https://github.com/aska-physical/control-kalman-riccati-certs) on clean `main`
Remote commit `8f26fb276bd34a7fedfeab8ba6b213a75ae1f0d3` matched the local and anonymous clone heads.
- `make check` PASS locally and in a fresh anonymous HTTPS clone under `/tmp`. Clean clone removed.
- Clone run with `OMP_NUM_THREADS=1` took 10.71 s. Peak RSS 166,456 KiB. Local peak 168,632 KiB.
- 550 JSONL records across 5 datasets. Byte regeneration PASS. SHA256SUMS verified 21 files.
- SHA256SUMS digest `c91d4fe0d496e594f8fb03d33053b38bb4fcfbab8e5f4abb1a43c734028f7b03`.
- 20 rational updates plus 18 RTS steps on 3 trajectories. Zero residuals, PSD differences and joint posterior agreement.
- 4 binary32/64 witnesses. All naive determinants negative. All Joseph results bit-symmetric and positive definite.
- 11 plants, 8 DARE/Bellman certificates, 8 observers, 3 left and 3 right PBH obstructions.
- 256 filters per dimension. Scalar, AVX2 and AVX-512F each matched 16,896 words with 0 differing bits.
- Faults rejected per suite · 2,257 filter/RTS, 188 float, 399 control, 55 native input, 50,688 C bit flips.
- Fresh clone timing medians across 7 samples of 512 passes. Speedups relative to scalar for all four kernels together.
- 2×2 · scalar 22.29 ns/filter, AVX2 7.83 ns (2.848×), AVX-512F 5.67 ns (3.929×).
- 4×4 · scalar 229.67 ns/filter, AVX2 80.73 ns (2.845×), AVX-512F 54.08 ns (4.247×).
- Strict C11 PASS. ASan + UBSan PASS on all three paths and 55 input faults.
- Python PASS in `-I -B`, `-I -O -B`, `-I -B -W error`. No warnings, bare asserts or caches.
- `aletheia audit-check` PASS locally and in clone. Extended source scan PASS, 4/4 scripts passed.
- WEIGHTS=0. No host paths, secrets, internal IDs or model/vendor names in public source or README.
