# Two transit times across a four-year gap
[PR 12](https://github.com/Foundation-0/astr0/pull/12) · `feat/exact-transit-ephemeris` → `main`
Commit `b5f176ff169b91429017d0555cd0c8e592b4992a` · 12 new files, no changes to existing files.
Main had two prose files, no tables, workflows or tests. None of the seven open PRs touched these paths.
All data are controlled synthetic examples. No archive calls, telescope measurements or candidate claims.

## Exact periods and orbit certificates
Fixed day 0, second centre 10224/7 ± 1/10000 d. Four bright sectors leave two of ten bands in [110,400] d.
8 cycles → [102239993/560000,102240007/560000] d. Next centre [920159937/560000,920160063/560000] d.
4 cycles → [102239993/280000,102240007/280000] d. Next centre [102239993/56000,102240007/56000] d.
Extra bright [169,196] d excludes the half-period. The [473,500] d sector alone removes the third-period band.
Uniform 10k, 50k and 100k steps hit 0/10001, 0/50001 and 0/100001 nodes. Both bands missed in all three.
Cycle 10000 folds to 9999999999/100000000000 d inside vs binary64 0.10000000055879354 d outside 1/10 d.
For n=4,8 respectively, radius 10^-10, Krawczyk norm ≤ (7658,3010)/10^9 and slack ≥ (999992,999996)/10^16.
Both Hessians have inertia (7,0,0), minimum pivots ≥ 0.3246 and 0.4907. Loss(8)−loss(4) ≥ 73416740/10^12.
Free-epoch local minima only. Rational time residuals and physical Kepler bounds agree on separation.

## 25% replacements, correct period / false alarms
Each entry uses 32 injections and 32 matched nulls. No rejected ties or wrong periods.

| Channel | Least squares | Median | Huber |
| --- | --- | --- | --- |
| Transit | BLS 1 / 0 | 0 / 0 | 26 / 0 |
| Velocity | Lomb–Scargle 0 / 0 | 5 / 0 | 32 / 0 |

10,000 permutations per series. Holm 1/20 per 384 tests at each of 0, 10 and 25% under exchangeability.
Two known aliases, circular RV follow-up. Forty replacements bound the Huber scale without guaranteeing recovery.
Local replay passed in three isolated Python modes. Both C11 builds matched Python detection bytes.
GCC -O3 1,970,983 scans/s, ASan/UBSan 350,865 scans/s over 1,920,192 scans each. Peak RSS 65,916 KiB.
Fresh archive replay also passed. [CI replay](https://github.com/Foundation-0/astr0/actions/runs/49055175298/job/150893363672) was QUEUED at the single check. Remote success unconfirmed.
