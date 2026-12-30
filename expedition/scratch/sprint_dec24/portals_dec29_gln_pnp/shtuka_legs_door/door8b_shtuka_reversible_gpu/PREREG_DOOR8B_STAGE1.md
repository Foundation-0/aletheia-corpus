# Door 8B · Stage 1 preregistration

This is a synthetic, single-pass test on one idle RTX 3080. Freeze this document, the layer, the runner and the rational verifier together in `SHA256SUMS`. CPU debugging and abbreviated training precede the first CUDA run. No GPU tuning, seed substitution, early model selection, rerun after a scientific kill, or deletion of slow arms. Keep the entire receipt, including kills.

## Scope and interpretation

The transferred results are the unconstrained SPD optimum in [Door 5B](../door5_axiomatic_forward/DOOR5_AXIOMATIC_SHTUKA_FIRST_REPORT.md), the silent bands and reversible payload in Door 5C, and the frozen relative value frames in [Door 3A](../door3_compute_transfers/DOOR3_BARE_OPERATOR_COMPUTE_BREAKTHROUGHS.md). For an SPD prior A, the derivative of tr(AH) − log det H is A − H⁻¹. Its Hessian on nonzero symmetric X is the strictly positive squared Frobenius norm of H⁻¹ᐟ² X H⁻¹ᐟ². Thus H* = A⁻¹. This is the free SPD problem. Extra fixed-form constraints in Door 5B can change the optimizer.

For rows X and A = C Cᵀ, use W = C⁻ᵀ and Z = XW. Then WWᵀ = H*. Under X′ = XP and A′ = PᵀAP, H′ = P⁻¹H*P⁻ᵀ. The residual Q = CᵀPW′ is orthogonal. We know P in a controlled covariance test and transport the frame with it. Given a product R, the local action QᵀRQ takes ZQ to ZRQ. There is no inference of an unknown basis from A. Transport the whole regularized prior. Adding a fresh identity ridge after a shear would change the experiment.

A unit quaternion acts on the right by a real orthogonal 4 × 4 matrix. With frozen frames the value action is RᵢᵀRⱼ. A common tape preserves the entire row Gram matrix in the working coordinates. Different words acting on different examples preserve individual norms but need not preserve cross-example inner products. There is no claim about weighted attention mixtures, a quantization floor, real perplexity, or the stronger deployment targets in [Unlock 3](../NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md).

## Execution contract

The working directory is this folder. Use the local aletheia-gpu Python with isolation and bytecode disabled. The runner uses only the standard library, local layer, PyTorch and one board telemetry backend. All inputs are synthetic. The two modes are disjoint.

```bash
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum --check SHA256SUMS
CUDA_VISIBLE_DEVICES="" "$py" -I -B run_door8b_gpu_bench.py --device cpu --smoke
```

For the later GPU slot, use a fresh shell where the assigned card is visible. Point HOST_RESOURCE_GUARD at the supplied host guard. Only the later operator invokes this command.

```bash
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum --check SHA256SUMS &&
"$py" -I -B "${HOST_RESOURCE_GUARD:?set path to host_resource_guard.py}" \
  --min-mem-gib 12 --require-gpu-idle -- \
  timeout 480s "$py" -I -B run_door8b_gpu_bench.py --device cuda
```

CPU writes `STAGE1_VERDICT.json`. CUDA writes `gpu/STAGE1_VERDICT.json`. The runner writes an incomplete receipt before work and checks the four hashes before and after. The final JSON uses strict finite serialization and atomic replacement. CPU smoke can exit 0 with scientific failures, always has stage1_pass false and leaves GPU-only observations null. CUDA success, scientific kill and runtime error return 0, 1 and 2 respectively. A timeout, malformed record, missing receipt, discrepancy in the seal, missing telemetry, incomplete grid or nonfinite result cannot count as a pass.

Use FP32, highest matmul precision, deterministic algorithms, one CPU thread and CUBLAS_WORKSPACE_CONFIG=:4096:8. No compilation, CUDA graphs, mixed precision or downloadable weights. All RNG streams start on the host. Stress seeds are 811, 823, 827, 829, 839. Learning and birth use the first three. No aggregate can rescue a failed seed.

## Task 1 · Frozen transport

Use 32 rows at width 32, eight heads, L in {64, 256, 1024, 4096}. For each seed draw normal X, A = I + FFᵀ with Fᵢⱼ distributed as N(0,1/64), a QR orthogonal P and a special-linear P with independent proper orthogonal factors and log-spaced singular values from 1/4 to 4. Reuse the same seed across lengths. Form PᵀAP in FP32 with split products and a compensated pairwise sum for this small probe, symmetrize and compare to independent FP64 targets. Keep the ordinary FP32 matrix-product metric error and maximum entry error alongside it. Both use the same FP32 Cholesky solver. The extra arithmetic constructs a controlled input, outside the timed rollout. Unit-normalized Gaussian quaternion tapes are shared across rows. Active positions are 1,5,…,L−3. The identity between modifications has zero payload cost. Every prefix maximum includes time zero. Identical silent states need no duplicate materialization.

| Arm | Timed computation |
|---|---|
| ShtukaLogDetSU2 | Cholesky, triangular solve, whitening and K = L/4 batched block actions |
| dense_residual_rmsnorm | L independent dense residual matrices with standard deviation 0.15/√32, RMSNorm with epsilon 10⁻⁶ after each residual |
| matched_op_gauge_control | Same solve on coordinate-reversed prior, same event times, same kernels with D⁻¹ R D for D = diag(1,2,1/2,3/2) |
| uncalibrated_su2_no_logdet | Identity metric, original SU(2) tape |
| scrambled_leg_null | Same metric and event multiset, randomized order with a required change > 10⁻³ in the sorted vector of head product traces (max norm) |

The wrong gauge is an invertible similarity in a mismatched frame. Its drift need not reproduce Door 5C's absolute 2,136. The order null preserves isometry by construction. The trace check rules out replacing the product solely by conjugation, cyclic rotation or head relabeling.

Record maxₜ ‖Gₜ−G₀‖F/‖G₀‖F for Gₜ = ZₜZₜᵀ in each arm's working coordinates. Report the reverse adjoint defect separately. Audit the timed endpoint against the trace. For each scramble report relative Frobenius errors of H′ against (PᵀAP)⁻¹, of PH′Pᵀ against A⁻¹, of PH′Pᵀ against the arm's own H, and of transported states against ZₜQ. Use the maximum over prefixes for sparse paths, endpoint for the dense diagnostic. Also record maximum absolute entry error of H′. Even uncalibrated paths get the reference frame Q in this probe. The calibration comparison uses the target metric. Identity alone is already self-equivariant under O(d), so its self-error cannot measure recovery of a nonidentity metric.

Count classical scalar arithmetic, with a multiply and add counted separately. For d channels and b rows the sparse payload costs 7bdK. The additional calibration costs Σⱼ₌₀ᵈ⁻¹(d−j)(2j+1) + d³ + bd(2d−1) for Cholesky, triangular inversion and dense whitening. Dense costs bL(2d²+3d+2), counting mean, ridge and reciprocal square root. The fourfold event reduction compares identical block kernels at two event densities. Report the full modeled ratio against the dense arm separately. Counts exclude addressing, input and tape construction, auditing, logging and backend-specific padding. Timings include the actual Python dispatch, schedule checks, layout conversion and all per-rollout calibration. Rotate arm order by seed.

## Task 2 · Non-Abelian word classification

Use the binary tetrahedral subgroup of SU(2), with eight signed coordinate axes and sixteen signed half-vectors. All models see identical scalar-first four-component group elements. Predict the ordered product as one of 24 classes. An independent Hamilton multiplication table generates labels. There is an explicit group inductive bias in the candidate, with no product table or target supplied to the forward path. This tests length transfer for represented group elements. Discovery from arbitrary symbol names is outside scope.

Train 256 AdamW steps at L = 16, 64 IID uniform words per step, zero weight decay, global norm clip 1 and cosine decay from 0.01. Use the last iterate. CPU smoke uses 12 steps. Evaluation uses 576 balanced examples per length in {16,64,256,1024}, in batches of 12. Train generator seed is s+10000 and evaluation seed is s+20000+10L. Record held-out accuracy, null accuracy, training and inference tokens/s, gradient maximum, first and last loss, and training and inference peak allocated VRAM.

* Candidate uses eight independent 4 × 4 token projections initialized at I plus Gaussian noise of standard deviation 0.12. Each head whitens its projection with a local ridge 0.001, then normalizes that head's action. A balanced product tree compiles every four actions into one leg, then composes the legs in order. Read out the transported unit value. The 920 parameters include a learned linear classifier and bias.
* Dense Transformer has 920 parameters, width 8, two heads, causal RoPE attention, two pre-RMSNorms, a width-25 GELU feedforward and last-token readout.
* Sparse MLP has 1,368 parameters. It shares the leaf design and pair tree. Each merge uses affine 8→4, ReLU, affine 4→4, left residual and per-head normalization. Scalar arithmetic is 64+32+4+12 = 112 per head per internal node, matching 16 four-term dot products. The count excludes comparisons, indexing and sign-bit changes. All L−1 nodes are charged, including compilation of the legs.

For a quotient-safe null, independently sample replacement words conditional on their own product. Randomize the complete 24 × 24 crossing of true and replacement products. For each word draw a fresh uniform prefix and solve the last token by the Latin multiplication table. Never give the label to the model. Each pair occurs once. This removes even center, conjugacy-class and abelian quotient shortcuts. A product-only predictor scores exactly 24/576 on the null. A prefix-sensitive learned predictor can miss that value. The candidate gate is literal equality without rounding or a fitted chance interval.

## Task 3 · Online birth

Use the same 16-token distribution with training seed s+30000, held-out seed s+40000 and model seed s+50000. Run 160 steps and expand after 120 updates. Smoke uses 16 and 12. Keep optimizer state for the old bank. Clip gradients separately per optimizer group so the new readout cannot rescale the old update. Reproduce the same initialization, minibatches and birth in every policy. Compare loss and logits on the identical minibatch immediately before and after appending four heads. No shared normalization or cross-bank statistics are allowed. The new unit features have component RMS 1/2 and an independent zero readout. The chain rule gives zero incoming loss gradient on the first backward pass. Check the outgoing gradient of every head then the incoming bank gradient on the next pass.

* Differential keeps the old global cosine and starts the new group at 0.01 with a local cosine over the remaining steps.
* Single cosine keeps both groups on the original clock.
* Naive freeze freezes the existing bank and bias at birth and trains only the new bank on the global clock.

Report pre-birth and final held-out cross entropy, accuracy, readout norm and gradients. Evidence for curing the late-birth penalty requires strictly lower final held-out loss under differential LR than each other policy on all three GPU seeds. This separate diagnostic cannot substitute for any gate.

## Measurement and resource limits

For every stress and evaluation cell, warm up once and synchronize. On CUDA repeat complete calls for ≥0.30 s, ≥3 calls and ≥2 board samples, synchronizing each. Fail if sampling stalls for 3 s. Record aggregate wall time and enclosing CUDA events. Throughput counts logical row-steps or input tokens, including silent positions. CPU smoke takes one call and leaves CUDA fields empty. Time evaluation on clean words only. Validation, null inference, random generation and telemetry setup are outside the cell.

Read power and used memory for the selected GPU UUID via pynvml or nvidia-smi. Sample from a background thread with 25 ms pauses. Require ≥2 readings per timed window. Integrate board watts by trapezoids with constant boundary extensions. Report nvml_avg_power_w, energy_j_per_tok, energy_tok_per_j and energy_wh_run per window, plus sampled Wh across the instrumented run including training and audits. These are whole-board estimates without idle subtraction. Short peaks may escape polling. Track allocator peaks across resets and require allocated, reserved and sampled total board memory each < 2 GiB. Stop at a budget check at 475 s and require total measured wall < 480 s. The outer timeout is a second limit. The GPU run will test these limits.

## Task 4 · Decision rule

| Gate | All required comparisons |
|---|---|
| KG-1 | Each seed at 1024 has drift < 10⁻⁴ and 100 × drift ≤ positive matched-op control drift. |
| KG-2 | For both bases at all lengths and seeds, candidate metric, pullback, self and path relative errors are each < 10⁻⁴. For both compensated and ordinary prior construction require metric error < 10⁻⁴ and candidate metric error × 100 ≤ positive uncalibrated metric error. Report the separate 10⁻⁵ engineering target. |
| KG-3 | At 1024 on each seed, dense/candidate scalar ops ≥ 2, candidate/dense throughput > 1.15 by both synchronized wall and CUDA events. |
| KG-4 | On all six (seed, L) pairs at 256 and 1024, candidate beats both controls and chance strictly, and candidate null hits equal 24/576 exactly. |
| KG-5 | All nine births have absolute loss and maximum logit jumps < 10⁻⁵, active features, strictly positive first outgoing gradient per new head, zero first incoming gradient and positive second incoming bank gradient. |

Only a complete, within-budget CUDA run passing all five gates succeeds. Any failed comparison kills the stage. Report CPU gate diagnostics without transferring them to CUDA.
