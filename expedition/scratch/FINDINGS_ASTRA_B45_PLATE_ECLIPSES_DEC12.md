# ASASSN-21co period windows and permutation calibration

- [PR #5](https://github.com/Foundation-0/plate-eclipses/pull/5) is open against main.
- Branch `feat/exact-box-robust-ephemeris` at `e19769775d7342d5ecd08273dc2c29a71a797f99`.
- Compared with c0b7b0b, all 16 files are additions. The only file outside the study is its filtered CI workflow.
- Inspected README, source, results, workflow availability and open PRs #2–4 before implementation.
- [Study and replay instructions](https://github.com/Foundation-0/plate-eclipses/blob/e19769775d7342d5ecd08273dc2c29a71a797f99/studies/exact-box-robust-ephemeris/README.md)
- The input evidence is the repository's derived CSV, ephemeris JSON and target roster. No astronomy API calls.

## Conditional findings
- 3 dim and 305 bright labels at 80% comparison coverage, core 23–39.6 d, modern timing radii 3 and 5 d.
- Exact continuous P in [4339.693656, 4344.253656] or (4231669411/1950000, 2172.126828] d.
- The long branch projects to JD [2463626.193656, 2463636.753656], 28 January–8 February 2033.
- The short branch also recurs in 2033 and first predicts 20–28 February 2027. No unique orbit follows.
- At 60% the bands persist. At 40%, bi1569 makes the four dim constraints inconsistent.
- dsb764 and dsb920 exclude P/3 and P/4. b38867 trims the half-period band.
- Independent rational Krawczyk checks certify two strict local minima of the depth-regularised Lorentzian fit.
- The shorter alias has a loss advantage >0.26199 under that model. Two synthetic epochs give rank 3 and P = 36525/k.
- Both synthetic grid probes miss all windows at 10k, 50k and 100k steps. The C contact sweep and exact projections agree.

## Permutations and defects
- 10,000 within-series permutations of 574 real detections, each scanning 19,737 periods ≥3,000 days.
- BLS and Huber each have 0 exceedances, median 107. Holm upper bounds per method are 31/10001 and 3348/10001.
- The other 30 targets lack plate tables and are assigned p = 1 solely for these bounds.
- Synthetic trials include 31 paired replicates per condition and 10,000 permutations per dataset.
- At 10% defects, BLS / median / Huber recover 15 / 31 / 31. Holm false alarms are 18 / 0 / 0 out of 31.
- At 25%, recovery is 18 / 27 / 31 and recovery with Holm rejection is 15 / 0 / 31. Holm false alarms are 12 / 0 / 0.
- Clean null Holm counts are all zero. Structured defects break exchangeability. Huber is exploratory.
- Exact tables are in `findings.json` and `synthetic_trials.csv`. All 558 synthetic Holm entries were independently recomputed.

## Verification
- All 17 tests passed under python3 -I -B, -I -O -B and -I -B -W error for both builds.
- Strict GCC C11 -O3 and -O1 -g ASan/UBSan builds passed with warnings as errors and identical results.
- Full replay on Python 3.14 took 110.7 s with maximum process RSS 358800 KiB and 1,870,000 permutations per build.
- Optimised throughput including setup was 3,237 target and 121,951 synthetic permutation scans/s.
- Both workflow commands passed on Python 3.12. Diff checks and working tree are clean.
- Single hosted check at 2026-12-13 00:15 UTC found [replay (optimized)](https://github.com/Foundation-0/plate-eclipses/actions/runs/49044435303/job/150858278225) QUEUED and [replay (sanitized)](https://github.com/Foundation-0/plate-eclipses/actions/runs/49044435303/job/150858277782) QUEUED. Hosted success remains unconfirmed.
