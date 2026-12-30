# Door 23 | Stage 2 preregistration

Frozen for one guarded RTX 3080 run. The question is whether calibrated SU(2) transport alone or with 32-byte attention can deliver long-context inference efficiency, language modeling quality and associative recall together. A separate test compares four ways of spending nine seconds on the same language task. Door 8B is prior evidence only. No Stage 1 result enters a decision here.

## Decision rules fixed before GPU execution

The seeds are **2303, 2311, 2333**. Every strict comparison must hold separately for all seeds. Within each of KG-2, KG-3 and KG-4 a single candidate must clear every required cell. Different gates may have different qualifying candidates. Record both arms and every control even on failure. A suite pass requires five passes and valid resources. Report the intersection of the qualifying sets before claiming that one architecture meets all three performance goals.

| Gate | Pass criterion |
|---|---|
| KG-1 | For each seed and all five arms, changing byte t+1 leaves every logit through t exactly unchanged at t in {0,30,31,63,94,126} of 128. Across every prefix at L in {16,64,256,1024}, maximum absolute scan error and maximum block Frobenius norm of QᵀQ−I are each < 1e-5. Metric inverse residual < 1e-5. Both calibrated arms and all nine Task C expansions require absolute loss shock and maximum absolute logit shock < 1e-5. In the two-arm probe require nonzero incoming weights, zero outgoing weights, zero initial incoming gradient, positive per-head outgoing gradient and positive per-head incoming gradient after one outgoing update. All 216 rational associativity checks must pass. |
| KG-2 | Pure or Hybrid must reach **≥2.0× wall tok/s AND ≥1.8× tok/J** relative to RoPE on the same seed at **both 1024 and 2048**. All peak memory checks must be strictly below 4 GiB. No modeled speed substitute. |
| KG-3 | Pure or Hybrid must have strictly lower FP32 validation bpb than both DiagLinearSSM and UncalibratedSU2 at **both 512 and 1024**. Report signed candidate minus control bpb against all three controls, including RoPE, at all three lengths. |
| KG-4 | Pure or Hybrid must beat both DiagLinearSSM and UncalibratedSU2 in held-out accuracy on **both ordinary MQAR and Q8 at 512 and 1024**. Each required accuracy must exceed the maximum of its random-label null, scrambled-input null and 1/16 by **at least 0.10 absolute**. Report accuracy differences against all controls. |
| KG-5 | All nine expansions must pass both shock bounds. Differential must have strictly lower validation bpb than Naive Freeze and Single Cosine, each **3/3**. Report Differential minus Full Scratch and both other policies in bpb and completed updates, even when negative step advantage or inferior quality results. |

Ties fail strict comparisons. There is no averaging away a seed failure, post-hoc choice of length, reranking by test performance, early stopping, tuning on GPU outcomes or substitution of null accuracy for a control. A RoPE win remains visible even when it does not veto a gate. A smoke result cannot pass Stage 2.

## Pinned real text

Use cached Salesforce WikiText-2 raw v1, English Wikipedia contributors, Merity, Xiong, Bradbury and Socher, *Pointer Sentinel Mixture Models* (2016). Read each file into memory once and hash the same bytes that PyArrow parses. Stop on mismatch. The offline card at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo/eval/data/source/wikitext/README.md` lists CC BY-SA 3.0 and GFDL in metadata and CC BY-SA 4.0 in prose. This local benchmark distributes hashes, code and metrics only. Preserve attribution and check the applicable terms before any corpus redistribution.

| Absolute parquet file | SHA-256 |
|---|---|
| `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/train-00000-of-00001.parquet` | `e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7` |
| `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/validation-00000-of-00001.parquet` | `204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c` |
| `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/test-00000-of-00001.parquet` | `5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91` |

Split at single-level headings surrounded by blank rows. Drop those headings, concatenate nonempty body rows as stored and encode UTF-8. Require 600/60/60 unique case-folded titles and unique SHA-256 body hashes after byte lowercasing and whitespace collapse, pairwise disjoint. Test participates only in integrity and exclusion checks. No example crosses an article boundary.

Form 129-byte train windows every 128 bytes within each article. Discard a window if its exact 64-byte slice starting at offset 0, 1, 64 or 65 occurs at **any** offset in either held-out split. This covers both possible 128-byte substrings. It excludes 62 of 84,840 windows. It does not claim an absence of common short phrases. The retained ordered bytes hash to `2981e8f4f93244d532dd5f2f076822d4319d9815a8992713b68742952d42d647`.

Use one centered 2,049-byte validation window per article, rounding start down. The ordered hash is `7c508c189ad5912add44132c82a71d6260829cb5ab1f3082a0972784f0b4f2a7`. Predict bytes 1 through 1,024 inclusive, always the same 61,440 targets, reshaping shifted inputs and targets into separate contexts of L bytes. Reset state and position at every boundary. Divide summed cross entropy in nats by target bytes times ln(2). This is a fixed validation subset, not a published full-corpus score.

## Models and audit

All arms use 256 byte IDs, width 64, two pre-RMSNorm residual blocks with SwiGLU, final RMSNorm, untied embedding and readout, no biases, no dropout. Model initialization uses the CPU default generator reset to the paired seed. Pure and Uncalibrated start with identical weights. Each model has 32,768 embedding/readout weights, 320 normalization scales and 2 × 53,248 projection weights. Exact total **139,584**. Hybrid reallocates 12,288 weights per block from the feed-forward layer to attention. No dummy parameters.

For each head use four rows U of the quaternion projection. With A = UUᵀ + 0.001I = CCᵀ, take W = C⁻ᵀ. Then H = WWᵀ = A⁻¹ is the stationary minimizer of tr(AH) − log det H over SPD matrices. Apply WᵀU before normalizing each quaternion. This gauge depends only on weights. Uncalibrated omits exactly this map. Treat a zero quaternion as identity.

Use Door 8B's scalar-first real right action R(q). Parallel inclusive Hillis-Steele products compose earlier blocks on the left at strides 1,2,4,… . Extract and renormalize the first row of each product, yielding Pₜ in the unit-quaternion representation. For each head transport the running value as (Σₛ≤ₜ vₛ Pₛᵀ)Pₜ / √t for one-based t. Apply a learned sigmoid read gate and an outgoing projection. The verifier compares to an independent FP64 Hamilton recurrence on CPU using the same FP32 inputs, 2 sequences × 16 heads. The exact oracle also checks noncommutation and rational norms.

Hybrid adds a parallel three-head, 16-channel/head band with 32 keys including self. Each 32-query tile uses 63 padded keys with a causal band mask. RoPE uses four 16-channel heads, base 10,000, causal scaled dot-product attention. DiagLinearSSM composes affine maps with sigmoid diagonal retention, additive writes and sigmoid read gates by parallel prefix. Feed-forward widths are 192 except Hybrid at 128.

| Arm | Parameters | L128 FLOP | L512 FLOP | L1024 FLOP | L2048 FLOP |
|---|---:|---:|---:|---:|---:|
| ShtukaLogDetSU2_Pure | 139584 | 35513920 | 145833920 | 295723456 | 599696832 |
| ShtukaLogDetSU2_Hybrid | 139584 | 38819648 | 159056832 | 322169280 | 652588480 |
| Control_RoPE_Transformer | 139584 | 40945536 | 272309760 | 834026496 | 2825680896 |
| Control_DiagLinearSSM | 139584 | 32147712 | 128982912 | 258358656 | 517503360 |
| Control_UncalibratedSU2 | 139584 | 35379328 | 145699328 | 295588864 | 599562240 |

Modeled FP32 forward per sequence, all logits. MAC = 2 FLOP. For n tokens and m = Σ₂ʲ<n(n−2ʲ) scan nodes, charge 128m/head for the real matrix scan and 64n/head for value transport, or 3m/channel for diagonal recurrence. Gauge per head is 64D+16+30+64 for Gram, regularization, Cholesky, triangular solve and applying the factor. Each attention pair costs 4 × channels + 5 × heads, counting full n² or padded local tiles. Fused kernels may skip masked work.

Use 4D+3 per RMSNorm token, 6D for both RoPE rotations, 3 per SwiGLU hidden unit, one per residual addition per channel and 24/head for the two quaternion normalizations. Charge 4D+1 per token for transport accumulation, gating and scaling or 3D for diagonal gates. Elementwise nonlinearities count as one. Ignore memory traffic, permutations, sign changes, masks, angle generation and lookup. The runner emits all components. Only measured wall and energy ratios decide KG-2.

## Workloads

Use PyTorch FP32 highest matmul precision, one CPU thread, host RNG streams, no training cache or compilation. CPU smoke uses deterministic algorithms. CUDA uses native kernels, with no promise of bitwise training replay. Use AdamW (β₁=0.9, β₂=0.95, decay 0.01, default ε), global gradient norm clip 1.0 and peak LR 0.003. For fixed budgets the multiplier at update i is (1+cos(πi/N))/2, zero-based. All training sequences are length 128, batch 16. Use fresh weights per task, seed and arm. Rotate model order by 2i in A and 2i+1 in B for seed index i in the table order, policies by i in C.

### A | Real-text byte prediction

192 updates per model per seed, 393,216 training targets, sampling the fixed train windows uniformly with replacement (seed + 10,000). Evaluate FP32 bpb at 128/512/1024 without any longer training. Before quantizing, measure forward inference at 128/512/1024/2048 on the first four validation windows, resident inputs, all byte logits. Warm for ≥0.50 s, then time ≥1.50 s of complete groups of four forwards with synchronization after each group. Include dispatch and synchronization. No backward pass, tokenizer, cache or data transfer in these intervals.

Report W8A8 minus FP32 bpb at all quality lengths. Use symmetric nearest-integer quantize/dequantize, range [−127,127], scale max(max abs,1e-12)/127. Use one scale per embedding row and per effective linear output channel after gauge folding. Use static per-input-feature activation scales from one FP32 pass over the first training batch. Keep residuals, normalization, attention and scan internals and accumulation in FP32. This measures quantization error only. No claim of INT8 kernel performance.

### B | Multi-query associative recall

256 updates, 524,288 input tokens, 16,384 supervised queries per model per seed. Every batch contains eight ordinary and eight non-Abelian episodes. Use seed + 20,000 and +30,000 respectively. Each episode starts with four four-token bindings and ends with four four-token queries in random order. The gap contains independent noise. Input queries contain no answers. Score the final key symbol of each query over 16 possible values. Labels are sampled independently with replacement. Train on query losses alone.

Ordinary keys are distinct IDs from 32. In Q8 use 1,i,j,k and their negatives. Sample four different products from ±i,±j,±k. Encode each as an ordered pair of signed, distinct imaginary axes. Query the same product using another factorization with reversed axis order and appropriate signs. Reversing a factor pair without adjusting signs flips the product. This stress combines product recognition with retrieval.

Evaluate 128 unseen tables per kind and length (512 queries) at 128/512/1024. Seed + 40,000 + L for ordinary and +50,000 + L for Q8. Take the first 128 unseen tables from 256 generated rows. Exclude train and earlier evaluation tables after sorting bindings by semantic key, ignoring factorization, filler and query order. Record exclusions and table hashes. Compare the trained model with its own independent uniform replacement labels and with a random permutation of the four stored values, keeping queries and original labels fixed. The second null retains the value multiset and can exceed 1/16.

### C | Equal-wall growth

Pure starts at eight heads per layer and adds eight per layer in independent banks. Preserve all old weights and optimizer state. Initialize incoming projections normally, outgoing projections to exactly zero and new optimizer moments fresh. Full Scratch starts at the same final two-bank layout with both outputs active. Draw a common stream of 4,096 train minibatches per seed (seed + 60,000). Use successive minibatches as completed steps permit. Reject exhaustion. Validate at L=128 on the same bytes as A.

Each of four policies gets exactly 9.0 s per seed split at 3.6 s. Exclude initial construction and final validation. Charge birth, the paired first-batch shock probe, optimizer changes, updates and synchronization to the slot. Synchronize after every step. Close dispatch 80 ms before each boundary uniformly, reject any step finishing beyond the boundary and hold the model until the boundary. Reject empty phases or a birth start or slot exit delayed by ≥25 ms. Record last completed step times and counts for both phases.

All policies use the global wall-fraction cosine before the split. Differential then holds new LR at peak and old LR at 0.35 × peak. Naive Freeze disables old gradients and uses peak on new weights. Single Cosine continues the original cosine on all parameters. Full Scratch uses that same cosine throughout. No new LR restart in Single Cosine. The separate oracle probes both calibrated models on a fixed batch, updating the new projections once by SGD at 0.1 before checking incoming gradients.

## Measurement validity and resource limits

Expose exactly one device named `NVIDIA GeForce RTX 3080`, `GeForce RTX 3080` or `NVIDIA GeForce RTX 3080 Laptop GPU`. Use its CUDA UUID for nvidia-smi power.draw and memory.used queries with a 25 ms delay between calls. Store completion timestamps relative to process start, watts and bytes. Integrate by the trapezoid rule with constant edge extension in each timed window. Require ≥5 positive samples and maximum gap <0.40 s. No idle subtraction. Report tokens/time, joules/token, tokens/joule, average watts and Wh. Power readings may be smoothed by hardware.

The run energy interval spans first through last board reading, including oracle, warmups and cleanup. Total useful tokens count task training, scored validation forwards including quantization and scrambled inputs, and timed inference. Exclude calibration, warmups and diagnostic forwards from that denominator. Only matched inference windows enter KG-2. Reintegrate the raw samples before accepting each window. Suite elapsed time includes imports and data loading.

The 60 timing windows and 12 growth slots require about 228 s before rounding. A planning allowance of 35 ms × 6,720 updates leaves about 116 s before the internal 580 s deadline for evaluation, setup and cleanup. At 8,192 inference tokens a 16-head FP32 rotor tensor takes 8 MiB. At 2,048 training tokens each scan level is at most 2 MiB per layer. A dense four-head L2048 batch-four score tensor is 256 MiB. These are sizing estimates. Measure allocated and reserved peaks and sampled board memory, each strictly <4 GiB. Cap process allocator at 3.5 GiB, clear cuBLAS workspaces and cached blocks after releasing tensors, require zero live allocated bytes. The outer guard times out at 595 s.

## Seal and receipts

Verify both manifests from this directory before launch. The runner checks the exact ordered preregistration manifest before and after the experiment. SHA-256 detects changes relative to a trusted manifest digest. Keep that digest separately. A party able to replace every local file can also replace unsigned checksums.

Write a provisional INCOMPLETE receipt then atomically replace it with finite, sorted JSON after file and directory synchronization. CPU writes `STAGE1_VERDICT.json`. CUDA writes `gpu/STAGE1_VERDICT.json`. Exit codes are 0 for successful smoke or GPU pass, 1 for scientific kill and 2 for an invalid run. Broken seals, malformed or incomplete grids, telemetry failures, nonfinite metrics, resource violations and timeouts cannot pass. Preserve the original run on failure.

CPU smoke executes all seeds and lengths with two updates of batch two in A and B, two validation articles, four recall episodes per kind and length, one untimed inference per speed cell, and five growth steps with birth after two. No performance or energy estimates enter that receipt. Gate fields remain UNMEASURED_CPU. Require R4 byte equality, unit tests, and a byte-identical smoke replay before handoff.
