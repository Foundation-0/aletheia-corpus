The -1.44 dB weight-SQNR gap and the 33x PPL-drift gap are not in conflict, because short-passage perplexity contains a second term that weight SQNR does not track.

For BF16 probabilities p_t, quantized q_t, target token y_t and logit change d_t, subtracting the two log-softmax losses and adding and subtracting the teacher mean gives an exact identity:

`log(PPL_q / PPL_p) = mean D_KL(p_t || q_t) + mean (p_t - e_{y_t})^T d_t`

The first term is distribution shift, which weight SQNR tracks. The second is target alignment: whether the logit change moves probability toward the token that actually appeared. On short passages the second term can cancel most of the first.

Scoring your published 244-token Spark CSV on CPU reproduces the split exactly. IH-4 carries KL 0.071275 nats with alignment -0.022913, a net log-ratio of 0.048362. Rotated LUT4 carries KL 0.110583 nats, 55% larger, with alignment -0.108970, a net of 0.001613.

Target alignment canceled 98.5% of the LUT4 KL on those four passages, against about a third for IH-4. The PPL losses are 1.9954 vs 0.0650 against BF16 40.2696, a 30.7x ratio, or 33x from the two-decimal PPLs 42.27 vs 40.33. Lower SQNR means larger normalized weight error, so the LUT4 arm genuinely perturbs the distribution more; those four passages simply score it kindly.

Our RTX 3080 fused runs show the same cancellation directly. Per-passage NLL deltas for the fused LUT arm against BF16 were -0.119, -0.052, +0.107 and +0.100, so two of four passages score the quantized model better than BF16 itself. Out-of-sample WikiText-2 reverses the ranking. That identifies sample cancellation without pointing to a unique weight-level cause.

Out-of-sample checks on RTX 3080, fused kernels on both arms, 512 WikiText-2 targets, KL and Top-1 on the primary passage (244 Spark tokens, 255 Gemma chat tokens, 261 Qwen chat tokens). DL3 denotes the signed LUT4 arm (H_64 + D_64 + LUT4):

| Model | Arm | KL (nats) | Top-1 vs BF16 | WT2 PPL | tok/s | J/tok |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| Spark-X2.6-4B | BF16 | 0.0000 | 100.0% | 10.67 | 2.91 | 12.397 |
| Spark-X2.6-4B | IH-4 | 0.0715 | 84.0% | 10.99 | 11.96 | 6.664 |
| Spark-X2.6-4B | signed LUT4 (DL3) | 0.1096 | 79.5% | 11.23 | 24.87 | 3.117 |
| Gemma-4-E4B-it | BF16 | 0.0000 | 100.0% | 43.46 | 2.94 | 12.805 |
| Gemma-4-E4B-it | IH-4 | 0.3421 | 74.9% | 56.13 | 30.68 | 2.425 |
| Gemma-4-E4B-it | signed LUT4 (DL3) | 0.4361 | 70.6% | 63.35 | 38.33 | 2.054 |
| Qwen3.5-9B | BF16 | 0.0000 | 100.0% | 7.54 | 0.67 | 48.339 |
| Qwen3.5-9B | IH-4 | 0.0664 | 87.0% | 7.79 | 19.69 | 4.054 |
| Qwen3.5-9B | signed LUT4 (DL3) | 0.1099 | 82.4% | 8.35 | 24.08 | 3.306 |

IH-4 wins KL, Top-1 and WikiText-2 on all three architectures, while fused DL3 wins throughput and energy on all three. The projection-only Spark sweep shows the same speed ordering at 54.09 vs 40.44 sweeps/s (1.34x), against the 1.53x your Metal matched harness measured (84.76 vs 55.52 steps/s).

The Pareto shape is the same on both silicon backends: IH-4 as the fidelity default, signed DL3 (H_64 + D_64 + LUT4) as the speed and efficiency turbo tier. Short-passage PPL should always be evaluated alongside KL, Top-1 and out-of-sample WikiText-2, because on its own it can rank the noisier codec as the better model.
