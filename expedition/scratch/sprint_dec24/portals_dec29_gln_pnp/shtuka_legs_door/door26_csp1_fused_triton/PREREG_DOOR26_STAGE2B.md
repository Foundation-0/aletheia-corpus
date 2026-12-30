# Door 26 | Stage 2B preregistration

This protocol tests selective forgetting and end-to-end scan speed on one RTX 3080. Door 23's accuracy and timing gaps motivate both hypotheses. They do not isolate either mechanism. A successful run requires all five gates. No best-seed, best-length, checkpoint, power-window or post hoc control selection is allowed.

## Frozen scope

The first full CUDA receipt goes to `gpu/STAGE1_VERDICT.json`. The runner reserves it exclusively and checks the ordered `PREREG_SHA256SUMS` before and after work. Preserve the first attempt, including failures. The seal includes the local sources and every imported Door 23 and 8B source. Python runs isolated with bytecode disabled. Use the guarded launch in the preparation report. Do not change seeds, shapes, optimizer budgets or thresholds after GPU exposure. No remote data, downloads, concurrent work or timed CPU substitutes.

CPU smoke and the optional standalone GPU preflight have separate receipts. Neither can pass Stage 2B. The full run always executes Step 0 before timing. A clean full pass exits 0 and a scientific kill exits 1. Runtime errors exit 2. Missing evidence, a broken seal, invalid telemetry, a nonfinite result, incomplete coverage or an interrupted job cannot count as a pass.

## Architecture and hypotheses

For a left action let h₋₁ = 0 and hₜ = aₜ ⊗ hₜ₋₁ + bₜ. Store a = αq as four real coordinates, with unit q and α = sigmoid(wᵀx + β) per head, β initialized to 2. The map for the later token acts last.

```
(a₂,b₂) ∘ (a₁,b₁) = (a₂ ⊗ a₁, a₂ ⊗ b₁ + b₂)
dₜ = ∂loss/∂outputₜ + conjugate(aₜ₊₁) ⊗ dₜ₊₁
∂loss/∂bₜ = dₜ
∂loss/∂aₜ = dₜ ⊗ conjugate(hₜ₋₁)
```

Hamilton multiplication is associative and its norm is multiplicative. Each transition has operator norm α and real determinant α⁴. Nonexpansion applies to the homogeneous map. At α = 1 an aligned injection can accumulate linearly. A uniform bound α ≤ ρ < 1 and bounded injections give a geometric bound. The unitary boundary uses an explicit fixed gate. At identity rotation the scalar gate is shared within a quaternion. Door 23's diagonal control allows four different channel gates per group, so the general diagonal control is outside this special case. The LogDet calibration is on the positive definite projection Gram matrix, separate from the transition determinant.

Use two width-64 pre-RMSNorm residual blocks and SwiGLU. For each four-row block Q of the incoming rotation projection, A = QQᵀ + 0.001 I = CCᵀ. The unconstrained SPD optimum of tr(AH) − log det H is H* = A⁻¹. Apply C⁻¹Q, then normalize the resulting quaternion with identity at zero. Door 23 acts on the right. Conjugating both inputs and the state converts its convention to the left scan. Fold signs into the projections, keeping its sigmoid readout and 1/√t normalization for all quaternion arms. The fixed-unitary model accepts Door 23 Pure weights directly. Its evaluation has a floating-point reassociation difference. The learned gate and FF budget compensation both change between the unitary and contractive arms.

| Arm | FF bytes / words | Parameters bytes / words |
|---|---:|---:|
| CSp1_LogDet_Pure | 187 / 268 | 139744 / 139872 |
| CSp1_LogDet_Hybrid | 123 / 204 | 139744 / 139872 |
| Control_RoPE_Transformer | 192 / 273 | 139584 / 139712 |
| Control_DiagLinearSSM | 192 / 273 | 139584 / 139712 |
| Control_UnitarySU2 | 192 / 273 | 139584 / 139712 |

Each block has 16 quaternion heads or 64 diagonal channels or four 16-dimensional RoPE heads. Hybrid adds three 16-dimensional causal local heads, window 32 including the current position, with masked 32×63 tiles. Use fused PyTorch SDPA for the CUDA RoPE arm, with the math fallback disabled. Diag uses its own scalar affine Triton scan. All three quaternion arms share one scan implementation. All weights train. Word models replace the 256-way byte embedding and output with linear 4→64 and 64→24 projections, read out the last position and spend the saved budget on the feedforward layers. They use the same mixing blocks. Weights are trained anew for each task.

CUDA uses FP32, highest matmul precision, FP fusion disabled for Triton, no AMP or device-side RNG. Initialize on the CPU. GPU-wide deterministic algorithms are disabled to permit fused SDPA. Use one persistent Triton program per batch/head or batch/channel. In each 128-token tile a parallel associative scan computes affine prefixes in registers and shared memory. Apply their action to the incoming state, then keep only the last state for the next tile. Tiles of a stream are sequential. A single launch per direction avoids global chunk summaries. The backward walks decreasing time, reads saved h and a and writes both gradients. Tail masks handle positive lengths including one. Contiguity copies, normalization and projections are included in end-to-end timings.

Modeled FLOPs cover one byte sequence and a full forward, MAC = 2. Charge logical serial updates of 32 operations per quaternion or 2 per scalar channel. Parallel affine combines, carry broadcasts, padding of the scan, memory transfers and backend details are outside this estimate. Count dense QK and AV over the full RoPE square, and over padded Hybrid tiles, plus five softmax operations per pair per head. Use Door 23's normalization, calibration, readout and activation conventions and add the gate projection and six elementwise operations per gated head. The receipt includes all components. These numbers cannot decide KG-2.

## Step 0 and Task 1

Run the sealed CPU oracle. Test exact affine associativity and the norm identity over rational examples. Compare the work-efficient FP32 Torch tree and its autograd gradients and explicit reversed adjoint against a sequential FP64 matrix recurrence and autograd on the same rounded inputs. Cover 1, 16, 63, 127, 128, 129, 256, 512, 1024, 2048 and 2051 with contractive, unitary and scalar diagonal scans. Use independent Gaussian probes from host seed 26000+L, sigmoid gates and normalized Gaussian rotations. For the lossless case scale injections and upstream gradients by 1/√L to control RMS. Measure maximum absolute errors over all entries. Test suffix changes, the Gram metric residual, three Door 23 control comparisons and seven model cut points per seed and arm.

On CUDA run the same probes expanded to the 64-channel specialization. Compare Triton output, dA and dB with PyTorch tree autograd. Check causal leakage and metric residual on device. Report the stricter joint <10⁻⁴ diagnostic. The standalone `--check-triton-on-gpu` requires this stricter target and clean resource checks, writes `gpu/TRITON_CHECK.json` and finishes without benchmarking. The full run applies the specified KG-1 cutoffs and stops on a parity failure.

For each L in 128, 512, 1024, 2048 rotate arm order by the length index. Use fresh seed 2303 and the first eight fixed validation sequences, resident inputs and shifted labels. Measure repeated full-model forward, mean cross entropy and backward, clearing gradients each iteration and excluding optimizer steps. Check finite loss and all parameter gradients. Exclude compilation and at least 0.5 s of warmup after the first checked pass. Synchronize every four calls until the measurement spans at least 1.5 s. Count input tokens once. Report synchronized wall tok/s, whole-board tok/J and Pure/RoPE ratios at every length. This workload differs from Door 23's inference timing.

## Task 2 | WikiText-2

Import Door 23's `door23_data.corpus` unchanged. Use only the cached Salesforce WikiText-2 raw v1 snapshot at revision `b08601e04326c79dfdd32d625aee71d232d685c3`. Attribution goes to English Wikipedia contributors and Merity, Xiong, Bradbury and Socher (2016). The loader checks train, validation and test parquet digests, verifies disjoint article titles and body hashes and removes 62 training windows with shared held-out anchors. No examples cross documents. The test split is for exclusion only. Ordered training and validation hashes must reproduce the [Door 23 audit](../door23_shtuka_stage2_real_lm_mqar/PREREG_DOOR23_STAGE2.md#pinned-real-text).

For seeds 2303, 2311, 2333 pair all arms on the same minibatches drawn with seed s+10000. Rotate arm order by twice the seed index. Use 192 updates of 16×128 bytes, cosine LR 0.003·(1+cos(πi/192))/2 from i=0, AdamW with β=(0.9,0.95), weight decay 0.01 and global norm clip 1. Evaluate the final iterate on the same first 1024 next-byte targets in each of 60 centered validation windows, resetting state every L=128,512,1024. Divide summed natural-log cross entropy by 61440·ln 2. Report signed candidate-minus-control bpb at every seed and length including RoPE.

## Task 3 | Two distinct 24-class word problems

[Door 8B](../door8b_shtuka_reversible_gpu/PREREG_DOOR8B_STAGE1.md#task-2--non-abelian-word-classification) used the binary tetrahedral group 2T. It has one nonidentity involution. S₄ has nine. Only genuine S₄ decides KG-4. Run the original `Words` task unchanged as a companion with the same five new arms. This reproduces its task and sampling, not its 920-parameter classifier.

For S₄ enumerate the 24 rotations of the cube through their permutations of four unoriented body diagonals. Give each arm the same fixed four-component unit quaternion lift of each rotation. Opposite lifts represent the same permutation. Compute labels with an independent permutation table p[q[i]] in word order. Never give a model any product, label table or supplied cumulative state. A separate oracle with known rotations and α=1 checks exact class recovery and the crossed null. This is a check of representation and order only.

Use Door 8B's train and test routines for both groups with seeds 811, 823, 827. Rotate by twice the seed index plus one. Train at L=16 on 256 batches of 64 uniform words using host seed s+10000. AdamW has β=(0.9,0.999), zero weight decay, clip 1 and cosine LR from 0.01. Test the last iterate at L=256 and 1024 with seed s+20000+10L. Cross each true product once with each independent replacement product, generating a random prefix and solving the last symbol separately for each. Report exact hits out of 576 on clean and replacement words against original labels. Use batches of 12. There is no null-based selection. Chance is 1/24.

## Fixed decision rules

| Gate | Requirement |
|---|---|
| KG-1 | Rational checks exact. CPU forward, both gradients, explicit adjoint, control and metric errors <10⁻⁵. Triton vs Torch forward <10⁻⁴ and both input gradients <10⁻³. GPU metric error <10⁻⁵. All causal probes give 0.0. |
| KG-2 | At 2048 Pure/RoPE ≥1.5 for tok/s and ≥1.4 for tok/J. Show all four lengths. |
| KG-3 | One fixed Pure or Hybrid must satisfy candidate bpb ≤ Unit − 0.25 and ≤ Diag + 0.05 in every one of 3 seeds × 3 lengths. |
| KG-4 | At both lengths in every seed on S₄, Pure accuracy ≥0.95 and each of Diag and RoPE <0.20. |
| KG-5 | All required outputs finite, valid NVML data, strict resource ceilings and zero live allocated bytes after cleanup. |

A Hybrid-only KG-3 win can satisfy the written stage rule. Report `pure_all_gates` separately for the stronger single-architecture claim. Never infer shared fitted weights across domains.

## Resources and evidence

Require a single visible device named exactly `NVIDIA GeForce RTX 3080`, `GeForce RTX 3080` or `NVIDIA GeForce RTX 3080 Laptop GPU`. Set the PyTorch allocator fraction to cap it at 3.5 GiB. Use Door 23's UUID-specific nvidia-smi power.draw and memory.used sampler with 25 ms pauses, recording seconds, board watts and used bytes. Integrate by trapezoids with constant edge extension, no idle subtraction. Require ≥5 readings and gaps <0.40 s per timing window and across the instrumented suite. Recompute energy from raw observations. Short spikes may escape sampling. Require sampled board peak, peak allocated and peak reserved each <4 GiB. Release tensors and cuBLAS workspaces before checking exit allocation. Start timing before imports. Check at 525 s, guard the child at 535 s and require total <540 s.

CPU smoke uses one untimed forward/backward per speed cell, two LM updates of batch two, two validation articles, and two word updates of batch four, scoring the first four words and replacements per cell. Run every seed, length and arm. Physical rates remain null. CPU verdict must be `CPU_SMOKE_ONLY` and every GPU gate unmeasured. Require byte-identical evidence from three isolated CPU oracle modes and two complete CPU receipts.
