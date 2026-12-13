# Exact zīj certification and synthetic copy errors
https://github.com/Foundation-0/bayt-al-hikma/pull/32
Commit `fcb385f386cc5a3fd3850e8d0662abe901325473` on `feat/exact-zij-krawczyk-huber`, based on `fe53f834801a31975d594799f936d6f78cf35574`.
16 additions only, including one path-filtered workflow. No path overlap with any of eight open PRs at preflight.
## Arithmetic
Unit sine truncated to 16 places is `0;01,02,49,43,11,14,44,16,26,18,28,49,20,26,50,41`.
At radius 60 the nearest ten places are `1;02,49,43,11,14,44,16,26,18,29`.
The supplied unit comparison matches nine places. Both exact truncation and rounding give 18 at place ten. Repeated binary64 extraction gives 17.
Adding 12/60^10 puts the exact ninth digit at 27 under nearest rounding. Binary64 ties to 26.
Sturm and Krawczyk isolate sin 3° and sin 1° at degrees 16 and 48. Degrees 8 and 24 apply to their squares.
On [0,7/400], L = 49/40000 < 1/800. Nine floored updates certify 14 leading places.
Four inverse equant cases and continuous sine, chord and centre bounds on 1° and 15′ grids.
At synthetic e = 1/238 all 720 midpoint errors are ≤0.995102 fifths. At 5037/28° the error is in [1.016548,1.016549].
## Controlled substitutions
Six tables of 40 eligible rows each. The drift has intercept 7 and slope 1 in sixth-place units.
At 10% all four robust methods recovered 22/24 swaps with no false alarms. Theil–Sen recovered both coefficients in 6/6 cases.
At 25% Huber and weighted Huber found 54/60. LAD and Theil–Sen found 52/60. Precision 1 and FPR 0 for all four.
OLS found 60/60 with 174/180 false alarms at 25%. Max slope error at 25% was 9926/224877 for weighted Huber and 1/22 for Theil–Sen.
10,000 fixed-flag assignment permutations per test, Holm over 60 at 1/20. Each robust method passed 5/6 then 6/6, OLS 0/12. Total 44/60.
Weighted Huber and Theil–Sen break down at 11/40 and 12/40 fixed-design response replacements. Plain Huber can lose uniqueness at 10/40.
All tables are derived. No manuscript attribution, leverage guarantee or historical error-rate estimate.
## Replay
14 tests in three Python modes, strict GCC C11 byte parity for nine updates, two traps, 729 interpolants and the 60 fits with calibration.
Clean archive, 120,000 assignments scored on five fixed flag vectors. O3 26,126,714/s and ASan/UBSan 15,953,203/s. These rates exclude proofs and I/O.
New study peak 57,716 KiB. Initial legacy workflow run with optional Lean exceeded the memory target at 599,180 KiB. Capped Python-only replay passed.
Clean Python 3.12 archive replay of all existing offline workflows peaked at 69,916 KiB and reproduced the verifier output.
One `gh pr checks` query showed all six checks pending. Remote CI remains unconfirmed. No polling.
