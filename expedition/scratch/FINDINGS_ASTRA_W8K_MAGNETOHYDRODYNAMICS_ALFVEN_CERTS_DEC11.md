# Ideal MHD verification · 2026-12-11

- [Public main](https://github.com/aska-physical/magnetohydrodynamics-alfven-certs) · Apache-2.0 · local and remote HEAD `93e37f13ff777a8184638aaa938b81bf0959381e`.
- Local and anonymous HTTPS clone `make check` PASS with OMP_NUM_THREADS=1. Clone clean and removed.
- Fresh clone took 6.10 s. Peak child RSS 149,740 KiB, sampled process-tree peak 157,548 KiB.
- All 6 JSONL files and SHA256SUMS reproduced byte for byte. 587 records verified.
- 168 Elsässer, 36 Walén, 300 waves, 48 force and flux, 27 centered obstructions, 8 CT trajectories.
- Integer and rational CT passed 624 cell updates and 780 cell divergence checks, all zero. Local magnetic energy balance PASS.
- Binary32 and binary64 each had 32/72 nonzero cell-steps. Integer hundredths had 0/72.
- Scalar, AVX2 and AVX-512F each passed 8,210 algebra cases and 590,720 CT cell-steps on 18 grids. Zero differing bits, max |div B| = 0.
- Python independently replayed 19 native algebra cases and 528 CT cell-steps.
- Rejected 3,849 record mutations, 648 drift mutations and 462 native faults across all three backends.
- Strict C11 PASS. ASan and UBSan PASS. Python PASS with `-I -B`, `-I -O -B`, `-I -B -W error`.
- `aletheia audit-check` PASS locally and on clone. Extended local audit PASS for 4/4 scripts.
- WEIGHTS=0. Zero warnings, bare asserts, caches, host paths, secret markers, internal IDs or model/vendor names in source.
- Fresh clone median speedups over scalar (7 trials × 1,024 passes), AVX2 / AVX-512F.
- 2D CT 2.18× / 2.97×, 3D CT 2.63× / 3.24×, algebra 1.87× / 1.88×.
