# Geophysical certificates verification receipt

[Public repository](https://github.com/aska-physical/geophysical-coriolis-rossby-certs) · Apache-2.0 · clean main
Remote SHA `243c480c6f3ef1e10134aafc01b688e775c1bf39` matched local HEAD, anonymous ls-remote and clone.

- PASS anonymous clone in /tmp, make check, clean worktree after build, clone removed.
- PASS OMP_NUM_THREADS=1. Peak RSS 153,284 KiB in the clone and 153,652 KiB locally.
- PASS SHA256SUMS and byte regeneration of 1,059 records across 3 JSONL files.
- PASS 12 balance grids, 520 cells per depth, 2 depths, 162 pointwise β-plane cases, 364 strip interiors.
- PASS 1,011 westward phase cases. Zonal groups split into 405 west, 204 stationary and 402 east.
- PASS 36 grids, 5,597 cells, zero Arakawa residuals. Naive moments both nonzero on 32 grids.
- The 3 × 5 centered mode blows up at t=4. Arakawa holds it fixed. Both binary drift witnesses reproduced.
- PASS native 63 grids, 71,583 cells and 65,672 waves. Scalar, AVX2 and AVX-512F differed by 0 bits.
- PASS all 149 faults rejected (9 polynomial, 20 corpus, 55 record, 26 stream, 39 native).
- PASS strict C11, ASan and UBSan, scalar fallback and all native cross-checks.
- PASS python3 -I -B, python3 -I -O -B, python3 -I -B -W error. Zero warnings.
- PASS aletheia audit-check and extended safety scan. WEIGHTS=0. Zero bare asserts, caches or leaks.

Median of five CPU timings, speedups relative to scalar on this host.

| Run | AVX2 grid | AVX-512F grid | AVX2 waves | AVX-512F waves |
|---|---:|---:|---:|---:|
| Local | 3.295× | 4.458× | 2.042× | 2.600× |
| Public clone | 4.017× | 6.181× | 1.537× | 2.738× |
