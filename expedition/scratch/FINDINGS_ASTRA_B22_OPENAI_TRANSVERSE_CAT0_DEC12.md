# SmolLM2-135M cloud paths, steering and jet probes
[PR #11](https://github.com/Moissanite-Labs/transverse-interp/pull/11) · [Update](https://github.com/Moissanite-Labs/transverse-interp/pull/11#issuecomment-7660369383) · `8c85abbbbf0ccf8a46a1ff2884945c73662ee798`
[Verification CI](https://github.com/Moissanite-Labs/transverse-interp/actions/runs/49027503612) · [CodeQL](https://github.com/Moissanite-Labs/transverse-interp/actions/runs/49027503598) · all 9 checks passed.
C11 CAT(0) max positive violation 4.97e−14 (midpoints 2.13e−14), 2,560 cases. Directed triangle 0, valuation residual 3.46e−11.
Geodesics/s C11 vs NumPy — 2D 3,798,596 vs 567,940 and 6D 269,106 vs 116,514.
Paths, 24 pairs — joint wins vs LERP and SLERP at 18, 22, 26, 29. Mixed at 2, 6, 10, 14.

Block 26, gain +0.5, 24 prompts per task. Cells give masked / neutral KL.
| Task | Cloud | Fisher geo | Linear | SLERP | Joint |
|---|---|---|---|---|---|
| Agreement | 0.000819662 / 0.000083629 | 0.000833258 / 0.000132874 | 0.000868562 / 0.000160662 | 0.000869464 / 0.000160965 | WIN |
| Pronoun | 0.00144979 / 0.0000604979 | 0.00149356 / 0.0000851111 | 0.00187853 / 0.000132891 | 0.00187636 / 0.000135317 | WIN |
| Polarity | 0.00467908 / 0.000374844 | 0.00470750 / 0.000666585 | 0.00564709 / 0.000467456 | 0.00562115 / 0.000466502 | WIN |
Calibration weights 0.25, 0.25, 1. Max cloud gain error 1.72e−5. Optimization and scoring share 20 neutral continuations.

Whole-packet recovery, m ∈ {5,7,9}, k ∈ {4,6,8}, e = 1…5. Counts of successful spikes and exact adversarial splices.
| Range | Spike trials | KSY exact | C11 | RS | L2 | Huber | Splices |
|---|---:|---:|---:|---:|---:|---:|---:|
| floor((3m−k−1)/6) | 288 | 288 | 288 | 79 | 0 | 138 | 18/18 |
| floor((3m−k−1)/4) | 464 | 464 | 464 | 79 | 0 | 141 | 18/29 |
The wider adversarial gate fails on 11 ambiguous inputs. Live 25% fault gate passes with known fault count.
At 2/8 target-logit packets scaled 10×, L2 → trimmed jet MAE across 72 prompts fell from 39.768 to 0.001877 for slope (21,188×),
0.078797 to 7.5114e−6 for step (10,490×), and 0.41797 to 7.8321e−5 for gain (5,337×).
CPU peak RSS 820.16 MiB. 41 tests × 3 modes, strict C11, ASan/UBSan and hygiene passed. WEIGHTS=0. Checkpoint deleted.
