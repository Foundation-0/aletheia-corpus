# Pullback Fisher geometry on SmolLM2-135M
[PR 11](https://github.com/Moissanite-Labs/transverse-interp/pull/11) · 5cdaebdbe2bae8cf9a942ef84ea0c1d1e678a120 · [Checks](https://github.com/Moissanite-Labs/transverse-interp/pull/11/checks)
PASS · [Verification](https://github.com/Moissanite-Labs/transverse-interp/actions/runs/49018469300) · PASS · [CodeQL](https://github.com/Moissanite-Labs/transverse-interp/actions/runs/49018469217)
C11 with mesh refinement, max path error / absolute loop error (rad). S² 1.16e-13 / 4.61e-13, H² 4.69e-14 / 2.92e-14. Warped gradient / connection errors 1.56e-10 / 3.20e-10.
Each block uses 24 pairs. K measures a regularized concept plane. E16 remeasures eight-edge paths with twice the integration resolution.
| Block | Median abs K | Mean loop defect | E16 geo | LERP | SLERP | Energy + barriers |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 1.0994 | .013162 | .13166 | .13935 | .12665 | mixed |
| 6 | .82343 | .0048892 | .12871 | .12340 | .11506 | mixed |
| 10 | .67215 | .00033993 | .11091 | .11977 | .11386 | mixed |
| 14 | 1.3141 | .00046089 | .11350 | .12297 | .12005 | mixed |
| 18 | .55841 | .00017756 | .10161 | .12064 | .11739 | WIN |
| 22 | .28136 | .00024910 | .09814 | .11665 | .11544 | WIN |
| 26 | .23410 | .00017314 | .18661 | .21497 | .21222 | mixed |
| 29 | .31113 | .00017189 | .22975 | .23746 | .23715 | WIN |

Block 22 missed five linear calibration shifts. Block 26 matched 72 fresh prompts within 2.29e-5 logits. Separate 5% norm panel max relative error 4.55e-14.
| Task | Gain | Masked KL geo | Linear | SLERP | Neutral KL geo / linear / SLERP | Joint |
|---|---:|---:|---:|---:|---|---|
| Agreement | .5 | .00083326 | .00086856 | .00086946 | .00013287 / .00016066 / .00016097 | WIN |
| Pronoun | .5 | .0014936 | .0018785 | .0018764 | .00008511 / .00013289 / .00013532 | WIN |
| Polarity | .5 | .0047075 | .0056471 | .0056211 | .00066659 / .00046746 / .00046650 | mixed |
One full-metric step recovered 101.13%, 99.98%, 100.86% of masked KL savings. Diagonal and rank one never recovered 95%.
C11 18,196 vs NumPy 1,950 paths/s, path / ladder errors 1.39e-16 / 1.37e-14. Peak model RSS 830.85 MiB CPU. WEIGHTS=0.
20 offline tests passed in all three isolated modes. Strict C11 and ASan/UBSan passed. [Full report](https://github.com/Moissanite-Labs/transverse-interp/blob/5cdaebdbe2bae8cf9a942ef84ea0c1d1e678a120/fisher-geodesic/REPORT.md)
Hygiene, basic audit and all 31 changed files passed. Root safety scan returned FAIL only for four existing binary PDFs. Their hashes and extracted text checks passed.
Existing local Lean checks reached 1,573.5 MiB peak child RSS, above 1.5 GiB. The separate theory replay hit its 6 GiB availability check locally and passed in CI.
