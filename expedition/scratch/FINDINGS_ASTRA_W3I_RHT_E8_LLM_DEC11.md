# Wave 3I · SmolLM2-135M · 11 December 2026

[Full report](../../astra-w3i-rht-e8-llm/REPORT.md) · [106 models](../../astra-w3i-rht-e8-llm/results/all.csv) · [Pinned inputs](../../astra-w3i-rht-e8-llm/results/inputs.json)
Local commit `bea8c3c660635a4ee299f2652f7f58a27dc16202` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3i-rht-e8-llm`.
CPU only, no downloads. Revision 93efa2f097d58c2a…, weights 80521b40…, calibration 3ad26b10…, test 1d570a1d… matched Wave 3B.
Every model covers 210 projections. The 32 × 128 test windows yield 4,064 next-token labels. FP32 reproduced 37.89682 PPL.

## Accuracy

**Right H128 E15 reached 179.56604 PPL with FP32 activations and 181.11980 with A8.** OOD MSE was 0.18247115.
The stream uses H64 tails, zero overrides, one 8-column LDLQ pass at 10⁻⁴ and two jointly fitted FP16 scales per output row.
25,505,280 linear B, 138,892,032 total B, 1.921875 bpw. The FP32-activation gap remains +141.66921 PPL, or 4.74× FP32.
It beat E15-weight (679.41) and Q2_K (9,050.78) in 32/32 windows each. The PPL ratios favor it by 3.78× and 50.40×.
Without feedback the two-scale H128 E15 scored 3,034.77. Fixed-scale LDLQ scored 270.49. Two-sided H128 G scored 264.94.
Matched H128 Mix15 scored 390.26. Fixed H64 favored Mix15 over E15, 358.39 vs 603.62. Two H64 scales reversed this, 307.16 vs 213.57.
[Ridge sweep](../../astra-w3i-rht-e8-llm/RIDGE.md) found the lowest weight PPL at 10⁻⁵ (391.29) and cost at 0.01 (2,319.90). Centering hurt all 12 pairs.
OOD MSE reached its minimum at 0.01 for all four arms. The 5,040 Hessian-shift identities closed within 2.55 × 10⁻¹¹ SSE.
Scale follow-ups were exploratory on the same 32 windows. One duplicated zero-ridge stream was caught and refit before scoring.

## CPU and verification

[Replay](../../astra-w3i-rht-e8-llm/PROFILE.md) found 850 of 12,600 E15-cost regions consumed 84.55% of wall time. The historical run lacks worker traces.
[Persistent pthreads](../../astra-w3i-rht-e8-llm/ENGINE.md) share 120 conversions and reclaim late tiles. Loaded H64 E15 D 8T linear rose from 19.37 static to 222.76 adaptive tok/s.
[H128 E15 G](../../astra-w3i-rht-e8-llm/WIDE_ENGINE.md) 1T → 8T gave 41.62 → 127.32 linear and 24.00 → 59.47 full tok/s. The 8T IQR widths were 57.89 and 22.06.
Same-run 8T full medians favored INT2 WS (92.80) and Q2_K (72.65). Some 4T cases beat 8T on this shared host.
Pre-quantization FP32 probe error ≤ 1.431 × 10⁻⁶. NumPy and C matched on 1T/8T three-token traces across ten models, 0 bit mismatches and 0 ULP.
ASan+UBSan clean on tested paths. [Isolated audit](../../astra-w3i-rht-e8-llm/results/check.log) stdout identical in three modes. All 19 mutants killed. Peak process RSS 362.42 MiB.
Clean local tree, no remote or tracked weights. All 316 SHA256SUMS entries matched disk and Git blobs.
SHA256SUMS digest `556db943b3a0704526d0985ca3c2c15dd4057765de269edcddab13390b057f1b`.
