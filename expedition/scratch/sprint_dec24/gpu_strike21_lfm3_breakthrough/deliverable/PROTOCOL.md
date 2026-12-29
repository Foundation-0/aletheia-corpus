# Local calibration of a four-bit LFM3 model

Use the pinned BF16 LiquidAI/LFM3-1.7B model at revision f72dfe953f534820b0cbbbff63b003fd2d43ced5. The hashes in pins.json and results/overlap.json fix the inputs. A has Gaussian levels, S1 has the first fitted scales, v1 adds the fitted final norm to S1, and M2 is the full second Jacobi step from S1. Keep the tied head, packed indices and FP16 scale format.

## Fitting and hyper-validation

Preserve the 64 × 256 forward batch. Only rows 0–47 contribute to fitting. Use four held folds of 12 rows to choose a ridge setting per projection group by summed prediction error. Use the original 12 choices in ridge.grid with separate penalties for the mean and deviations. For each projection apply the original BF16 weight directly to its student input. Clamp the relative change to ±0.25, multiply it by the step size, then use fold_pair on A's grid with the same 25% bound. Rank hyperparameters on rows 48–55. Break ties by first occurrence.

1. Fit the final BF16 embedding_norm.weight alone on M2 using factorial.readout with hinge enabled. Select its proposal by forward KL plus 0.05 times reference negative log likelihood (NLL). Defer the validation comparison to the single selection stage.
2. Start Gauss-Seidel at S1 with step 1 or 0.9. Probe all groups in a layer before committing that layer. Replay it to propagate the change. Keep the full step as a separate order control even if damping wins. Verify the simultaneous full step reproduces M2 byte for byte.
3. Recompute Jacobi updates from S1 and separately from M2. For each pass choose between 0.8 and 0.9 by hyper-validation KL. Also record the full third pass.
4. Use the lower hyper-validation KL of M2 and the chosen Gauss-Seidel arm. Compute all 153 local 16 by 16 normal equations with the full transformed input covariance and fixed codes. Pool before solving for one global table, or solve independently per projection. Shrink toward the original levels with 0.01 or 1 times the mean diagonal. Constrain the shared table to antisymmetry and check strict ordering. Round on an exactly reflectable FP16 grid. For each setting install the new levels and take one full local Jacobi scale step. Choose by hyper-validation KL. Global levels replace the runtime constant (zero checkpoint bytes). Per-projection tables require a 4,896 byte raw sidecar and are diagnostic. All methods add zero inference operations.

## Selection and freeze

Score rows 56–63 once per distinct state. Record both KL and KL + 0.05 NLL. Rank M2, M2+R, GS_S1, M2_damp, M3_damp and LUT_global by KL for the primary comparison. Register the readout separately if it strictly beats M2 by the combined objective. If M2 holds the KL lead, use this qualifying readout as BEST, otherwise retain the KL winner. Freeze both decisions, all slot hashes, code, protocol and calibration results before any evaluation data access. Never rerank by test. Reflect every fitted scale and level exactly about A, keeping the A norm as in the original scale control. For readouts this tests the scale direction only.

## Held-out checks

Check zero shared token 8-grams and decoded 64-character spans between calibration and each test set including prompts. Wiki 2K, Wiki 16K, GSM8K and ARC-C have 8 × 256, 32 × 512, 8 × 256 and 8 × 256 targets. Measure forward KL, reference perplexity, strict window wins against A, v1 and M2, and exact greedy 16-token matches to BF16 for both question sets. Match control KL to within 1e-9. R is the reflected increase over A divided by the absolute fitted change. Report 2(R−1)/(R+1) as a diagnostic.

Require gains over v1 of at least 3.5 percentage points of A KL on both Wiki sets and 3 on both question sets. Require 54 wins over A, 48 over v1 and zero reflected wins over A in 24 short and 32 long windows. For a new KL winner require strict KL improvement over M2 on selection and all four tests, and no worse perplexity on any split. The separately frozen readout can qualify if perplexity improves over M2 on all four splits and reaches or beats v1 on at least three. Require at least 99% of M2's reduction from A on every split and 99.3% across all targets pooled. Report both. Give the primary winner priority if both qualify.

Require unchanged codes, 153 changed scale tensors, zero nonfinite values, exactly 1,304,068,752 checkpoint bytes and zero extra operations. Match all cold logits in 176 blocks over 22,528 targets. Run three pairs in AB, BA, AB order with B the candidate. Warm up 16 steps after a 64-token prefill, prefill again and time 128 cached greedy steps. Require median paired throughput of at least 95%. Integrate sampled NVML power. Energy status is UNCONTROLLED_LAPTOP_NOT_CLAIMED.
