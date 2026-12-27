# Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4 | RTX 3080 Laptop 8 GiB
**HOLD for blinded audit.** IH-4 matched 4/5 greedy answers token for token. On P2, 3x + 7 = 28, BF16 gave 7 and IH-4 gave 9.
P2 first token with independent FP32 unpack was 9. Token-by-token prefill gave 9. The fused 7 minus 9 logit margin was -2.875 vs 1.75 upstream.
Text only, 8,953,803,264 parameters. IH-4 covers 200 projections, W8 covers embedding and head, 225 tensors retain source precision. Metal execution untested.
|128 greedy steps after prefill|tok/s|W|J/tok|Hz|Peak board / allocated MiB|Chat PPL|Top-1|KL from BF16 (nats)|P1–P5|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
|BF16 streamed|0.813538|33.769915|41.509961|100.000|6761.1875 / 6161.5532|10.50799041|100%|0.00000000|✓ ✓ ✓ ✓ ✓ (5/5)|
|IH-4 resident|20.172712|79.708914|3.951324|100.000|6205.1875 / 5603.5352|10.18811660|227/261 (86.9732%)|0.06637498|✓ ✗ ✓ ✓ ✓ (4/5)|

UNCONTROLLED_LAPTOP_NOT_CLAIMED. NVML sampled at 100 Hz. BF16 streams 23 blocks. Both arms scored the same 261 shifted chat targets, including template tokens.
NaN/Inf logits 0/0. Sequences with triple repeats BF16 0, IH-4 0. P3 executed each generated marking loop inside the supplied sieve against trial division for −2 through 257.
|Checkpoint|Bytes|File bpw|Projection bpw|Mean projection SQNR dB|Mean down dB|
|---|---:|---:|---:|---:|---:|
|IH-4|5,784,731,624|5.16851349|4.25|22.34629866|22.35553857|
|LPI-61 E8Y|7,973,535,744|7.12415541|4.502503|20.36616057|19.92567195|

Δ -2,188,804,120 bytes, -0.252503 projection bpw, +1.98013809 dB. E8Y SQNR uses local SiliQwen with matching manifest figures. Byte identity to the card-only snapshot is unverified.
E8Y requires a separate loader. Published H200 peak 8.112 GiB, 11.19 tok/s, WT2/C4 PPL 8.6010/13.4363. These use different hardware and corpora.
SQNR min / median / mean / max dB across 202 quantised matrices 21.899731 / 22.354449 / 22.564148 / 44.477738.
Down projections, raw LUT4 18.520069 / 19.861277 / 19.775293 / 20.198303, H64 IH-4 22.350633 / 22.354443 / 22.355539 / 22.366691. Both codec and rotation changed.
Kernel tests across six packed shapes and M ∈ {1,2,5,17}. FP32 max absolute error 1.14440917969e-05, min cosine 0.999999999999884. BF16 min cosine 0.999994366932348. M=1 projection graph replay passed.
|EXP-2 raw predictor, 32 layers|LUT4 ρ / p|IH-4 ρ / p|Gain ρ / p|
|---|---:|---:|---:|
|Mean column max/RMS|-0.72470674 / 0.00049975|+0.37060117 / 0.03798101|+0.72470674 / 0.00049975|
|Mean row max/RMS|-0.53555718 / 0.00199900|+0.63709677 / 0.00049975|+0.53555718 / 0.00199900|
|Excess kurtosis|-0.53629032 / 0.00249875|+0.07587977 / 0.68965517|+0.53629032 / 0.00249875|
|Max/RMS|+0.14589443 / 0.41779110|-0.44318182 / 0.01199400|-0.14589443 / 0.41779110|
|s1/s2|-0.44391496 / 0.01449275|-0.01502933 / 0.92403798|+0.44391496 / 0.01449275|
|s1/median spectrum|-0.51649560 / 0.00499750|+0.15395894 / 0.41229385|+0.51649560 / 0.00499750|

Mean column max/RMS ranked raw SQNR most strongly. Two-sided unadjusted permutation p with 2,000 shared shuffles, seed 20261226, plus-one correction.
Build board peak 697.1875 MiB. Three-mode parity passed. Cleanup 0 allocated bytes, maximum post-exit 2 MiB. WEIGHTS=0 added here. Repository had 988 prior matches and gained 398 unrelated cache or fixture binaries.
- model.safetensors SHA-256 `765fd241eac57cc950d6f2f145f63680252de85b74ec2256526f6990eca4af7d`
- qwen35_spheremap.py SHA-256 `a8aae023286b58d44ed7e01a116df20e8bacf8b29050b93d27d3b62d00270216`
Full precision, prompts, token IDs and traces are in eval_r1_fused_receipt.json. Predictor data are in exp2_qwen35_cliff_predictor.json. No upload.
