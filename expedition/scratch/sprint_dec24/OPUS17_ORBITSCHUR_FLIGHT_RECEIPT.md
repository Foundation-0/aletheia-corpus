# OrbitSchur-Flight receipt

Research prototype on synthetic orbital and attitude scenarios only. NOT flight-certified avionics or operational space-traffic software. CPU only, `CUDA_VISIBLE_DEVICES=""`, no ML, no Lean, standard library plus one C99 file.

**Verification.** `tests/verify_all.py --sums` passed **29,228 / 29,228** checks in each of `-I -B`, `-I -O -B` and `-I -B -W error`. Reports were byte-identical across modes and equal to `results/`. `sha256sum -c SHA256SUMS` matches 24 files. No `assert` statements. Of 17 seeded faults, 15 were caught at first. Added saturation and group-structure checks catch the other two and two further seeded faults. Wheel built, installed and ran.

**Attitude, 100,000 steps**
- Householder-WY error 2.4e-10 arcsec, norm drift 6.7e-17. C99 returns the same bits as Python and is **86x faster** (15.7 vs 1,350 ns/step, 3.5x with list conversion).
- Guarded Rodrigues 8.7e-10 arcsec, so the float64 gain is real but not operationally relevant. RK4 2.1 arcsec.
- Naive Q1.15 never moved in micro-pointing (24,300 arcsec error, deadband 6.29 arcsec/step/axis). Error feedback 5.8, dither 486.
- `q = 4/5` traps exactly `[-2, 2]`. Aligned damped product has `kappa_2 = 2^64`, repaired by a polar step.

**Conjunctions, 60 catalogs of 500 per scenario, two scenarios**
- Diagonal fusion's actual squared error is 27% and 37% larger than it claims. Correlated fusion is calibrated (1.004, 0.995).
- **Decision gains are small.** Diagonal pipeline misses +0.74 ± 0.34 points (drag-dominated) and +0.32 ± 0.43 (moderate, not significant). Fuel differences are within 2 standard errors.
- The drag-dominated scenario was added, and catalogs raised from 20 to 60, after the first runs showed no clear gap. Both are reported.
- Blackout update 22x faster than refactorization, 6.1x faster than a rebuild using the low-rank structure.
- Same-covariance fault loses exactly 2001/20020 bit. Chi-square power 0.0%, kurtosis 98.2% for the strongest fault, 1.5% for the weakest. Calibration floor `n >= 384`.

**Telemetry, exact integers.** `N_2(9) = 60 < 64`, so the order-64 dihedral table needs exactly 3 symbols. Delays 12/16/25 need 1/1/2 protected bits, walls at 17 and 26, plain 13/17/26 vs split 25/33/50 bits. The fault-group design table gives lower bounds, with codes verified for orders 8, 16 and 64 at `H = 8`.

**Paths.** Package `opus17_orbitschur_flight/` with `orbitschur_flight/`, `benchmarks/`, `tests/verify_all.py`, `results/`, `README.md`, `SHA256SUMS`. Nothing was committed or pushed.
