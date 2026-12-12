# Interferometric phase and mirror alignment
[PR #34](https://github.com/aska-physical/optifab/pull/34) · [47a1928bc5b38e63e58275a58a72845be2c89692](https://github.com/aska-physical/optifab/commit/47a1928bc5b38e63e58275a58a72845be2c89692)
[Study, proofs and full table](https://github.com/aska-physical/optifab/blob/47a1928bc5b38e63e58275a58a72845be2c89692/studies/optical-metrology/README.md) · feat/modulo-ksy-optical-phase-so3
CI passed, 7 of 7 PR jobs · [verification](https://github.com/aska-physical/optifab/actions/runs/49033621019) · [bar](https://github.com/aska-physical/optifab/actions/runs/49033621357)

240 simulated four-exposure pupils, 64² and 128², 4π–16π, 48 per rate split equally between iid dead/spiked and 3×3 clustered dropouts.
Each cell gives RMSE rad / tears % / exact orders % / ms per frame / frames per second. One integer piston removed, tears ≥π on the full pupil, orders on surviving readings.

| Damage | Itoh | DCT Poisson | Median + Poisson | Quartic |
|---|---|---|---|---|
| 0% | 1.0496 / 0.527 / 99.473 / 0.327 / 3057.7 | 1.3347 / 1.052 / 98.949 / 4.390 / 227.8 | 1.7913 / 3.330 / 96.670 / 5.981 / 167.2 | 0.00027355 / 0.000 / 100.000 / 10.707 / 93.4 |
| 5% | 2.3799 / 10.984 / 89.310 / 0.349 / 2866.1 | 1.4145 / 1.237 / 98.850 / 4.757 / 210.2 | 2.0539 / 3.681 / 96.358 / 6.462 / 154.8 | 0.00028775 / 0.000 / 100.000 / 12.624 / 79.2 |
| 10% | 3.5576 / 21.260 / 79.254 / 0.317 / 3153.3 | 2.4086 / 7.971 / 92.370 / 4.321 / 231.4 | 2.7255 / 6.421 / 93.661 / 6.330 / 158.0 | 0.00029029 / 0.000 / 100.000 / 10.431 / 95.9 |
| 15% | 4.4197 / 32.878 / 67.639 / 0.331 / 3024.7 | 2.5103 / 12.202 / 88.371 / 4.475 / 223.5 | 2.8561 / 9.279 / 90.913 / 6.533 / 153.1 | 0.00030814 / 0.000 / 100.000 / 12.978 / 77.1 |
| 25% | 5.1541 / 40.193 / 60.686 / 0.328 / 3049.9 | 3.1548 / 22.185 / 78.551 / 4.361 / 229.3 | 3.2501 / 15.271 / 84.886 / 6.558 / 152.5 | 0.00032488 / 0.000 / 100.000 / 9.547 / 104.7 |

All 240 model frames accepted, 98.70% fault recall, no false flags. Rejected all 240 matched scrambles and 240 out-of-model ripple frames.
Above Nyquist, a 1.25π/pixel tilt aliases to −0.75π. Even opposite ±π/2 slopes in both axes can explain the same readings with distinct quarter-pupil faults.
Three exact 25² fields, including sparse and dust fixtures with 156 faults each, matched all integer orders and masks. A steep diagonal half-turn attack triggered refusal.

4,608 noiseless fits including 1,024 exact π and 1,024 within 10⁻⁶ rad of π. Max Frobenius 1.770e−15, geodesic 1.213e−15 rad. Single Cayley refused 610 exact π poses and returned errors up to 2.828.
Distinct fitted frames caused the 0.474433 split seam. A 0.01 half-width blend reduced its sampled chord jump to 7.22e−14. Chord RMS 0.01642 vs 0.01021 hard and 0.20935 global, a 12.75× gain over global.
The two branches use four centres. κ₂(I+S) < √8. The primary chart at (2,0,0) gives √5, disproving √3.
Near-axis batch speed relative to NumPy Kabsch was 33.1× on triads, 24.1× on twelve rays and 19.4× with noise.
256 four-mirror chains, spiked exit-ray RMS 0.001284 rad vs 0.032910 Kabsch and 0.041596 split. The permuted control favoured Kabsch over Huber, 1.3797 vs 1.3861.
Strict C11 -O3 -Wall -Wextra -Werror, ASan/UBSan with leaks checked, 14 optical and 35 existing tests in all three isolated Python modes, verifier and rendered documents passed locally.
CPU only, WEIGHTS=0, single-thread BLAS, largest measured local replay RSS 82,128 KiB. No local Lean build.
Fit a common surface before assigning orders. Change coordinates at half-turns and blend distinct mirror frames across a finite band.
