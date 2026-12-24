# LPI-328 | Astra master synthesis and preregistered launch plan

**Decision.** Run SchurDiff first, then a compact Qwen with context-dependent FFNs, then a byte LM with causal Haar compression and associative memory. All three are hypotheses. **Cloud authorization today is $0.** No new GPU measurements accompany this plan.

## 1. Cross-lineage convergence matrix

Columns follow the blind [Neon](LPI328_BLUEPRINT_NEON.md), [Mistral 5](LPI328_BLUEPRINT_MISTRAL5.md) and [Qwen4-Max](LPI328_BLUEPRINT_QWEN4MAX.md) drafts. Agreement on a shared observation counts separately from agreement on an intervention.

| Mechanism or observation | Neon | Mistral 5 | Qwen4-Max | Independent proposal count |
|---|---|---|---|---|
| Conditional site selection in masked diffusion | Learned features, log-det stop | SRD-T variance × ΔV/cost | Confidence + log conditional variance | 3/3 Schur, three different scores |
| Marginal gain per cost, V moves more than K | Train rank-16 V refresh | Rank-8 probes for allocation | Rank-8 V-first refresh | 3/3 marginal routing, 2/3 asymmetric cache (N/Q) |
| Late error amplification | Jacobian penalty | JAQAS allocation | Re-audit and protect per base | 3/3 sensitivity, 2/3 explicit precision islands (M/Q) |
| Low-bit training | Damped ternary STE | Loaded Hessian, mixed QAT | Protected W4 QAT | 3/3 QAT, 2/3 ternary + damping (N/M) |
| Batch union saturation | 35 × 256 experts | Diagnosis only | 128-wide masks | 3/3 diagnosis, 2/3 block routing (N/Q) |
| Passive bulk with small active branch | Nested rank 8/4 residual | No | Rank-16 recurrent bilinear branch | 2/3 N/Q |
| SEIG-5 hysteresis | Width/rank gears | Layer gates | Context refresh | 3/3 controller, no common actuator |
| Deep tokens and paired RoPE | Mid-depth boundaries + Hermitian RLS | No such architecture | Repeated Haar merge/split + lift | 2/3 N/Q |

**Unique contributions worth preserving**
- **Neon alone** couples nested expert counts to residual rank and proposes staleness dropout. Its paired-key square-root RLS and learned quarter-rate middle are distinct from Haar merging.
- **Mistral alone** separates JAQAS from a NeDO layer-skip controller, adds SGQ4 update decorrelation and explicitly challenges the allocator with equally priced Cholesky GPTQ. Require the equal-byte GPTQ test for any future ternary claim.
- **Qwen alone** couples L21 recurrent context to compiled LOP3 routing, proposes a Haar detail decision at every depth and destroys Gram alignment while preserving marginal scores. Keep the last control in A.

### Evidence that changes the ranking

[V5 summary](SUMMARY_LPI325E_GPU_V5.md) and [full report](gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V5_REAL_QWEN_REPORT.md) give **overall FAIL**. Gates 1 and 4 passed. Gates 2 and 3 failed.
- Across 196 projections, FP16 speed ratios were 3.034/2.191/1.995/2.036× at B=1/2/8/32. Only B=1/2 used sparse kernels. B=8/32 used dense W4. Estimated B=1 EDP gain was 9.78×. Attention, residuals, norms and the head were excluded.
- At B=1, gate/up through down gained 3.526× over FP16 and **1.572× over W4**. The **2.893×** W4 ratio starts at SwiGLU and includes routed down. Effective Full W4 bandwidth reached 179.90 GB/s.
- On 1,024 WT2 targets, decoded FP16/Full W4/Normal/Cool PPL was 15.30/17.94/19.95/21.92. Normal and Cool each won 600/600 label permutations on PPL, dense KL and fitted-temperature PPL. Holm 6/601 = 0.009983 is conditional on those masks and text. The 1,200 trajectories cost 197.131 s.
- SEIG-5 entered under power at 65°C, exited at 62°C and later entered on diode at 70°C with zero chatter. Paired overhead peaked at +3.21944% versus +1.5%. Cool routed saving was 14.82799% versus 15%. Diode readings alone cannot certify either target.
- Free-mask KL peaked at 0.0803801 (B=32 Cool). Deployed B=2 Normal gave 0.0064844, falling to 0.0005258 with frozen masks. Full W4 itself hit 0.002308 at B=1. Preserve the 0.001 free-path gate and report frozen results separately.

### Kill the following claims before allocating compute

1. **Certified discrete commits or exact deep reuse.** [LPI-327](SUMMARY_LPI327_DIFFUSION_CONVERGENCE.md) proves a Gaussian determinant identity. Identical marginals permit either perfect agreement or independence (TV 1/2). Hidden Gram alone identifies neither. One pivot costs O(n²), a full order O(n³). Cap n at 65. Deep softmax renormalization changed 71/71 unchanged rows. An SVD of a true ΔV already pays for its production. Cache only unchanged L0 pre-attention rows if profiling justifies it.
2. **Independent top-4 blocks guarantee batch sparsity.** At B=32, independent uniform routes touch on average 1−(31/35)^32 = 97.94% of blocks. Even importing κ=8.2 gives 79.50% under the beta-binomial model, with no expert fit. V5 measured 99.853% Normal neuron union. Grouping rows can save MACs while rereading nearly every weight.
3. **Two-bit protected JAQAS or a 650 MB ternary release.** [V4](SUMMARY_LPI325D_GPU_V4.md) diagonal ternary 10,561.77 → V5 Cholesky 136.33 → W4 at {0,26,27} 84.55 PPL, still 4.71× Full W4. Equal layer sizes give (25×2.125+3×4.125)/28 = 2.339 physical projection bpw, about 850 MB including the tied FP16 table before extras. This comparison cannot isolate L26.
4. **A proven Jacobian clamp or free adaptive routing.** The [V4 FP16 chain](gpu_async_hardware_mcp/SOP27_WHY_PEEL_GPU_ASYNC_MCP_V4.md) rose 0.00180→0.09926. A trajectory ratio cannot identify a singular value. Isotropic unit probes average ‖J‖²_F/d. Loss Hessian products generally differ from JᵀJ products. LOP3 still spends instructions and registers. A gain label requiring the skipped block consumes its saving. Drop online probes and automatic cooling from the launch path.
5. **Lossless Haar reconstruction or million-token recall.** For a retained mean, (a,b) and (a+c,b−c) collide. MMᵀ=I does not imply MᵀM=I. Equal-phase conjugation cancels position, while 0.999^65536 ≈ 3.3×10⁻²⁹ for an unrefreshed decaying trace. V5's 160/160 XOR tests verify a feature. The mixed-difference obstruction only excludes additive separable scores.

## 2. Locked open-weight portfolio and Stage 2 recipes

Use one GPU, BF16 unless overridden, AdamW (0.9,0.95), decay 0.1, clip 1, 5% linear warmup then cosine to 10% of peak. Freeze data revisions, deduplicate against tests and retain notices. Each release includes weights, reference inference, optimized path, controls and raw paired results. Names are proposed destinations.

### A · ahrazzle/SchurDiff-0.5B-Coder | highest confidence in a decisive first test

Keep the open-dcoder trunk and train a 896→64 bias-free coupling head. For open site i use normalized pre-head state h at i−1, uᵢ=normalize(Wh), C=UUᵀ. Greedily take argmax(log pᵢ + 0.5 log(0.1+Cᵢᵢ)), pᵢ the greedy token probability. Break ties leftmost.

After k, remove it and update remaining C ← C−C[:,k]C[k,:]/(0.1+Cₖₖ). Rebuild every forward. Fit sigmoid(b+softplus(a)Cᵢⱼ²) on whether committing i alone flips j's top token, pooling both directions. This estimates interference. Recompute all deep states.

**Why first.** A small trained head can change which code tokens become irreversible together without changing the vocabulary or backbone. Engineers get a direct time-to-correct-code curve and a switchable selector. A spacing heuristic matching it ends the project.

**HF RTX PRO 6000, 6 h × $2.75 = $16.50.** From Run 1, tune W,a,b and rank-16 Q/V LoRA (α=32) on MIT/Apache-2.0 rows of [CodeParrot-clean](https://huggingface.co/datasets/codeparrot/codeparrot-clean). Use 4,096 updates × 32 sequences × 256 IDs, one random 65-ID span, mask a uniformly chosen count from 2 to 65 at random within it. Masked CE + 0.1 flip BCE on remaining open sites, one random open pivot per example with detached counterfactual, LR 3e−4 head and 1e−4 adapters. Merge adapters.

Release only if held-out HumanEval and MBPP pooled pass@1 matches or beats the best same-trunk PACT/confidence schedule at ≥15% less elapsed generation time, including selection. Report each suite and an AR comparison separately. Freeze comparator schedules on development data, then test once. No stale-KV acceleration claim.

### B · ahrazzle/Crystalline-Context-1.5B | bound the bytes before routing

Use V5 W4A16 g128 for all backbone projections. Keep all seven at L0/26/27 full width, use FP32 accumulation and residual addition there. At each other FFN sort channels by train mean squared SwiGLU activation × squared down-column norm. Pack in descending order, breaking ties by original index. Keep the first 24×256 as fixed core, next 256 as a context branch, discard ten blocks. Permute gate/up rows and down columns together before refitting scales.

For branch activation zₜ, c₀=0, output D[zₜ ⊙ (1+tanh(PQ cₜ₋₁))], then cₜ=0.875cₜ₋₁+0.125zₜ. Q is 32×256, P is 256×32, zero-init P. Fit per-channel gains on core and branch before down projection, initialized at one. Reset per document. Fuse gain and state update with SwiGLU. No cross-request sharing.

The FFN block union is exactly 25/35 FFN blocks even at B=32. The context gate changes contributions inside this fixed footprint. This deletes 294,912,000 projection parameters before the small gates. The name records parent scale (~1.25B retained). B must beat Full W4 on time at B=8/32 and a same-width memoryless student on quality. Pure ternary PTQ and unbounded expert unions are out.

**HF H200, 8 h × $5 = $40.** Start from Run 2. Train the compact FFNs, scales, gains and gates only, W4 fake quantization with STE, 4,096 × 16,384 tokens at length 1,024 on [FineWeb-Edu](https://huggingface.co/datasets/HuggingFaceFW/fineweb-edu) sample-10BT, LR 2e−5 weights and 2e−4 gates. Loss = 0.5 CE + 0.5 KL(Full W4 teacher ∥ student) + 0.1 relative squared L26 output error. Repack and rerun all gates on fresh documents. Require ARC-Easy accuracy within 2 points of Full W4.

### C · ahrazzle/Hermitian-Weft-151M | byte pretraining with a learned write policy

Use tied byte embeddings, 12 pre-norm residual blocks, GELU FFN width 4d. First and last two use causal 128-byte sliding attention. Eight middle blocks use 64-wide heads with four d×d Q/K/V/O maps. Local d=512 gives ~37.9M parameters, cloud d=1,024 gives ~151M.

For each completed four-byte frame emit the orthonormal Haar mean (a+b+c+d)/2 and one of three details ((a−b)/√2, (c−d)/√2, (a+b−c−d)/2). Choose by a shared learned linear score on squared detail channels plus three biases, straight-through softmax at temperature 1. Add a detail-ID embedding. Broadcast the sum of the two processed outputs from frame j only to frame j+1 via a residual skip. First frame reads zero.

Split each 64-vector Q and K into 16 complex pairs (a,b), rotate both by the same phase, normalize concatenated Re/Im(conj(a)b) to φ∈ℝ³². Per head S starts at zero, S ← S + 0.5(v−Sφₖ)φₖᵀ, read Sφ_q. Use chunked delta updates with exact sequential reference. State is 64×32 per head independent of sequence length.

**Nebius TF + HF H200.** Use [Token Factory](https://nebius.com/services/token-factory/models/qwen-models-inference) only to generate synthetic training text. Qwen/Qwen3-30B-A3B-Instruct-2507, 40,000 calls capped at 256 input and 768 output tokens each, $0.10/$0.30 per million = **$10.24 max**. Ask for short narratives encoding random entity pairs, verify final answers mechanically, reject duplicates and unsupported answers.

**8 h × $5 = $40 HF.** Train from scratch alongside a fixed-Haar control, sequentially, each 16,384 × 32,768 bytes, length 2,048, LR 3e−4, next-byte CE. Mix 90% FineWeb-Edu, 5% verified narratives, 5% synthetic binding by bytes. Retain the Run 3 answer loss. Require ≥0.02 BPB gain over fixed Haar on fresh text and ≥90% binding on 600 fresh 8,192-byte probes. Report undertraining and actual throughput.

## 3. Immediate RTX 3080 queue | $0, one worker at a time

**Preflight.** These are experiment specifications. GPU selector, compact kernel and chunked scan still require implementation. Use the [V5 host guard pattern](gpu_async_hardware_mcp/run_v5.sh), offline, idle GPU 0, ≥12 GiB host available, ≤60°C start, 20 Hz telemetry, pause at 78°C to ≤75°C. Cap peak VRAM at 7.5 GiB. Stop on Xid, 0xc8, OOM, invalid values or timeout. Release the process and cool before advancing even after a kill.

**Freeze before Run 1.** Seed 328 for initialization, ordering and controls. Use the optimizer schedule in §2 for local fits. Save hashes, paired per-unit losses, timings and failures. One fixed look. Six directional comparisons below, two per track. For w strict wins among n non-ties use exact one-sided Binomial(n,½) upper tails, p=1 if n=0. Holm across all six at 0.01, unrun p=1. Require both adjusted p<0.01 and every numeric gate. With no ties 152/256 or 337/600 clears even 0.01/6. No counting tokens, timing repeats or seeds as independent documents.
Inference assumes independent units and equal win odds under each null. Scope is conditional on the fitted models. Report ties and module/domain clustering. All remaining thresholds are engineering vetoes. No early success or test-set retuning.

**Read-only inventory verified here**
- A uses `~/hf-releases/diffusion/open-dcoder-0.5b-exp/model/{model.safetensors,tokenizer.json}`, fredzzp revision `d0d86d5b99960c05258bb1f8265dd91564dbac67`. The adjacent CPU-only core specifies the shifted head. Port its math to GPU.
- Python root `~/.local/share/uv/python/cpython-3.12.16-linux-x86_64-gnu/lib/python3.12`. Read UTF-8 `*.py` recursively excluding site-packages, test, tests, idle_test path components. No added specials. Of 592 files ≥256 IDs, 585 distinct 65-ID targets start at floor(length/2). Sort by SHA256(relative path), keep first per target.
- Under `~/.cache/huggingface/hub/` use `models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323/` weights and tokenizer, plus `datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/` train/test parquet.
- `datasets--allenai--c4/snapshots/1588ec454efa1a09f29cd18ddd04fe05fc8653a2/en/c4-validation.00000-of-00008.json.gz` contains 45,576 rows. Keep first ≥2,049 UTF-8 bytes per hostname and sort by SHA256(hostname), yielding 13,371. Zero-based rows [0,600) for B, [2048,2648) for C. C trains from `~/hf-releases/cache/wiki.train.raw` (11 MB). Hold C4 out of all fitting.

### Run 1 · A | 840 s hard stop including load, fit and scoring

1. Use Python files [0,256) for fit, [256,320) for development, [320,576) for test. Per file take the 128 IDs immediately before target and 65 masks (151643). BF16 trunk frozen. On fit use confidence ranks 1, 22, 44 and 65 per initial canvas as single-pivot probes. Fit the head for 200 AdamW steps, LR 0.003, batch 32 canvases, flip BCE. No gradients through trunk.
2. B=4, greedy, full recomputation. At forward t with r remaining rounds commit ceil(open/r) sites. Compare eight rounds against **(i)** confidence with PACT gap 8→1 relaxed to fill quota and **(ii)** identical Schur with randomly permuted feature rows, keeping logits fixed. Also run pure confidence at eight and ten rounds. Finish all slots including EOS. No code execution.
3. Primary is higher fraction of exactly restored IDs per file versus each of (i) and (ii). Require ≥2 percentage points mean lift over both and eight-round confidence, accuracy at least equal to ten-round confidence, and ≥15% less synchronized generation wall than ten-round confidence. Selector ≤10% of wall. This tests restoration, with possible base memorization. Functional pass@1 remains unproved.

### Run 2 · B | 2,700 s cap, kill on quality before timing

1. Reproduce V5 calibration (first 2,048 WT2 train inputs), join rows with double newlines. Cache next 32,768 train positions in 128-token windows on host. Layerwise fit gains and P,Q to frozen Full W4 FFN outputs, 128 steps/layer × 256 positions, relative squared error, LR 0.003. Fit **(i)** same parameters with current z replacing history and **(ii)** same fit with histories swapped between paired windows during fit only. At test give (ii) its own true history. Stream one layer at a time.
2. Require lower mean NLL per C4 document (first 257 IDs, 256 targets) against both controls and ≥1% aggregate PPL improvement over each. Also require ≤1.12× contemporaneous Full W4 C4 PPL and ≤20.1 on V5's four WT2 windows. Evaluate packed weights. Reject a mere width reduction.
3. Compare packed versus same-weight FP32 reference with independently evolved states. On the first 32 documents reserved for B, score the first 16 positions in batches of 1/2/8/32. Require mean KL(reference ∥ packed) ≤0.001 per batch size and worst token relative L2 after L26 ≤0.02 including position zero. Ablate only L26 by restoring FP16 residuals and projection outputs there. Keep FP32 through both residuals and projection outputs in the protected path. Record free and frozen-state errors. Require ≥2× reduction in worst L26 error versus that ablation.
4. At each B, warm 2 s per arm then 64 alternating paired blocks of 16 forced decode tokens after 128-token prefill, cycling independent C4 streams. Include state, KV, head, dispatch and synchronization. Compare median paired wall ratios (baseline/candidate) to V5-style sparse Normal at 1/2 and dense W4 at 8/32. Require ≥0.95× at 1/2 and ≥1.10× at **both** 8/32. Recheck fixed versus read-on overhead ≤1.5% at every B. No Cool claim.

### Run 3 · C | 5,400 s cap, 37.9M candidate

1. Train candidate, static Haar (always retain (a+b−c−d)/2), additive key/query (use unrotated a+b in place of conjugate product), and flat eight-layer sliding-attention control sequentially. Same seed, 1,024 updates × 4,096 bytes, length 512, LR 5e−4, 75% WikiText train and 25% generated binding. Flat matches 4 + 8/2 = 8 active block visits per byte. Require ≤1.10× flat training FLOPs, report peak memory and wall.
2. Binding generator uses four ordered pairs from {A,B}×{a,b}, four distinct ASCII digits sampled uniformly without replacement, one write per pair in random order, uniform query at end, random lowercase filler excluding a,b. Write as four bytes (keys, digit, newline) in first 16 bytes. End with two keys, '?' and answer. Add answer CE with weight 1 to mean byte CE. Test 600 independent fresh draws at length 2,048 with seed 329.
3. Require **(i)** lower bits/byte per held-out C4 document (first 2,049 bytes) than static Haar and **(ii)** higher exact digit accuracy per draw than additive. Require ≥0.02 mean BPB gain over static, within +0.01 of flat, ≥90% binding and ≥10 points over additive. Vary future suffixes at all four offsets and require identical past argmax and FP32 logits within 1e−5. Leakage kills immediately.

## 4. Spend gate and residual risk

**Hold all spend until the queue closes and Holm is final.** Only a passing track can draw its own allocation. No transfers or paid rescues. At [HF Jobs rates](https://huggingface.co/docs/hub/jobs-pricing) the ceilings are $16.50 + $40 + $40 = **$96.50 HF** ($24.50 left of ~$121), **$10.24 TF** (~$107.76 left of ~$118), **$106.74 combined**. No AI Cloud GPU credit assumed.

Check live balances, rate, license compatibility and data access before launch. Preserve ≥$20 HF even if the balance changed. Include startup, evaluation and retries inside each timeout. Reserve final hour per job for evaluation. Stop after 100 updates if measured remaining work cannot fit. Rounded-up training floors are 1.87k A tokens/s, 2.67k B tokens/s and 42.61k C bytes/s across sequential arms, before startup overhead.

A may learn only spacing. B may lose rare features or spend the savings on state. C may learn a local shortcut or lose to fixed compression. Retain negative results with the matched controls. No flagship claim survives a missed release gate.
