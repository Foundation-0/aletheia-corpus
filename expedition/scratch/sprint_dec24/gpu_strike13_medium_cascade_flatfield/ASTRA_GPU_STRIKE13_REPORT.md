# GPU_STRIKE13 | Dory-2.0-4B-SphereMap-v4-LUT4 on RTX 3080 Laptop GPU

**VERDICT: NO_RELEASE** · WEIGHTS=0 · No checkpoint staged.

Cascade Wiener reduced OOD KL in 8/8 windows and next-token loss in 5/8. Its 9.702081% KL reduction missed the 10% gate. The final affine correction retained the lowest OOD perplexity. Eight adjacent windows and selection among three candidates limit the inference to this split.

| Gate | Required | Measured | Decision |
|---|---|---|---|
| K-1 | ≥10% lower OOD KL, beat A and B on KL and PPL, null worse than A on both | KL 0.0356052362 exceeds 0.0354877644 cutoff. PPL 5.118701 exceeds B. Null worse on both. | FAIL |
| K-2 | Cascade OOD KL below teacher-forced Wiener | 0.0356052362 vs 0.0381791457 (Δ −0.0025739095) | PASS |
| K-3 | 0 B extra, absolute speed change ≤1%, max logit gap <0.0001 | 0 B, −0.054673% median paired speed change. Max gap 2.03125 ID and 4.54296875 OOD. | FAIL |

## Held-out scores

Strike 12 token hashes and both baselines matched exactly. Each split has 2,048 targets. KL is forward KL from BF16 in nats per token. Top-1 is agreement in percent. PPL uses raw next-token probabilities.

| Arm | ID PPL | ID KL | ID top-1 | OOD PPL | OOD KL | OOD top-1 |
|---|---:|---:|---:|---:|---:|---:|
| A · Unmodified | 21.016332896 | 0.051949512349 | 87.98828125 | 5.130873724 | 0.039430849297 | 93.359375 |
| B · Final diag_affine | 20.966580204 | 0.051855573897 | 87.3046875 | 5.107905821 | 0.039904634342 | 93.017578125 |
| 1 · Teacher-forced OLS | 20.938928819 | 0.048961332973 | 87.841796875 | 5.125277867 | 0.037010514794 | 93.798828125 |
| 2 · Teacher-forced Wiener | 20.944589806 | 0.050051490947 | 87.451171875 | 5.129888395 | 0.038179145656 | 93.45703125 |
| 3 · Cascade Wiener | 20.933517116 | 0.045805767629 | 88.28125 | 5.118700834 | 0.035605236175 | 94.140625 |
| 4 · Cascade + bias | 21.128752850 | 0.043735407598 | 88.671875 | 5.164381920 | 0.032346742923 | 93.994140625 |
| 5 · Permuted cascade | 21.157979216 | 0.062477701145 | 85.693359375 | 5.147251743 | 0.042084999937 | 92.822265625 |

## Where the correction stops

We fit the 52 physical layers on WikiText-2 train. The 24 recurrent layers keep their first-visit gains across all four passes. Permuting gains raised OOD KL by 6.73% over A. This supports channel alignment. It cannot establish a unique error mechanism.

On calibration, median layer cosine was 0.99280, forward attenuation 0.98372 and mean-offset energy fraction 9.29%. Even optimal local rescaling left a median 99.22% of squared branch error across 159,743 nondegenerate channels. A scalar cannot remove error orthogonal to its input across tokens.

Raw relative RMSE grew from 6.01% at layer 1 to 10.62% at layer 14. At the four layer 38 exits it reached 12.39%, 24.58%, 20.51% and 10.53%. Drift varied by pass. At layer 52, cascade reduced relative RMSE from 15.44% to 13.91% and the mean-offset share from 6.51% to 1.55%.

Bias reduced that share to 0.0036% and gave the lowest OOD KL, yet raised PPL on both splits. It costs 159,744 FP32 parameters (638,976 B) and 380,928 additions per token plus casts. The gain-only arms add zero inference FLOPs. Rounding FP16 scales before weight expansion differs from scaling BF16 outputs.

## CUDA events and board energy

Four alternating pairs used 8 warmup and 64 timed tokens per arm per pair. Speeds below are medians. NVML energy covers timed decode only.

| Arm | tok/s | W | J/token | tokens/J | Wh |
|---|---:|---:|---:|---:|---:|
| A | 36.691758 | 71.925466 | 1.960562 | 0.510058 | 0.139418 |
| 3 | 36.682561 | 72.344188 | 1.972904 | 0.506867 | 0.140295 |

The guarded run used 128.997 s of GPU wall time. The sampled session averaged 63.709656 W and used 2.275230 Wh. Peak board memory was 4,913.1875 MiB. CUDA released all tensor bytes. After exit the board showed 2 MiB and 0% utilisation.

[Reproduction](deliverable/README.md) · [Scores and gates](deliverable/results/summary.json) · [Power](deliverable/results/nvml.json) · [Layer measurements](deliverable/results/layer_spectrum.json)
