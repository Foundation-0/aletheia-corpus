# Exact vault envelope

[PR 14](https://github.com/aska-physical/funi-floors/pull/14) into `main` from `feat/exact-box-vault-envelope`.
Commit `f18f84193bd8b918cb7296b2c600cf2e4ed1f22b` adds the study and one path-filtered workflow. No existing files changed.
Both open PRs at inspection (#11 and #13) had disjoint paths.

## Interior failure
Use (L, f, t, η, δ, μ, fc) in mm, dimensionless ratios and MPa at 875 mm pitch.
Box = [9030,9050] × [317.45,317.55] × [61.22,61.24] × [0.11199,0.11201] × [2,14] × [0.24,0.26] × [29,31].
Nominal and 128/128 continuous-span corners pass. Joint checks pass over the box on j/15, j/16 and (2j+1)/32.
At (9040, 635/2, 6123/100, 14/125, 10, 1/4, 30), x/L = 5/24 gives e = 245/24 mm and e − t/6 = 1/300 mm.
P = 584361741824/1494873046875 exceeds the first fold in (39056080485489475909673, 39056080485489475911673) × 10^-23.
At 600 mm pitch only the kern fails. Thicknesses 245/4 ± 2^-49 mm alias to one binary64 tangency.

## Equilibria and catalogue
Perfect symmetric fold P = 1/2, earlier pitchfork P = 25/64. At residual ε = 10^-6 the positive-x folds lie in
(390555929160257970156732, 390555929160257970176732) × 10^-24 and
(499999999994879999989972, 499999999994880000009972) × 10^-24.
Both first-fold endpoints round to the same binary64 load while equilibrium counts fall from five to three.
23,478 designs yield 12,906 nominal passes, 5,022 box passes and 36 nondominated material/thrust pairs.

## Verification
Clean export, one thread, 3,005,184 full box classifications per build, excluding output, root isolation and Pareto filtering.
GCC C11 -O3 measured 43,561,506 boxes/s and -O1 -g ASan/UBSan measured 9,776,287 boxes/s.
All three Python modes and both C replays matched. Existing 43 + 4 tests passed in each mode and both root sweeps passed.
Peak child RSS was 53,952 KiB for the study and 71,744 KiB for the existing suite.
The single CI query confirmed both checks passed, [Floor verification](https://github.com/aska-physical/funi-floors/actions/runs/49053714456/job/150888549207) and [Vault envelope](https://github.com/aska-physical/funi-floors/actions/runs/49053714472/job/150888549396).

Scope is reduced rational 2D arch and vault rib models with synthetic seat and loading. No code approval, physical collapse claim or full 3D nonlinear shell validation.
