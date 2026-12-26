# LPI-325e · GPU V5 · Qwen2.5-1.5B on RTX 3080 Laptop

**Overall verdict: FAIL**

The fused router removed the batch-one selection bottleneck. The measured 196-projection gains cleared all three speed floors. The mandatory paired overhead, routed Cool saving and logit KL tests failed. The 600-pair causal null computation exceeded 15 seconds. Its cached statistical replay is timed separately.

| Gate | Decision | Binding evidence |
| --- | --- | --- |
| KG-325e-1 | PASS | Normal 19.948621 PPL ≤ 21 and KL from Full 0.089523 ≤ 0.15. 600/600 wins on each of six endpoints, all Holm 6/601 < 0.01. |
| KG-325e-2 | FAIL | B=2 read-on wall +3.21944% versus the +1.5% ceiling. B=2 is included in the worst pair test. |
| KG-325e-3 | FAIL | Worst mean logit KL 0.08038010 exceeds 0.001. Cool saved 14.82799% against 15%. |
| KG-325e-4 | PASS | 5549 NVML samples, 0 B exit, 2.0 MiB post-exit and 53/53 faults caught per mode. |

## Scope and calibration

One offline worker used NVIDIA GeForce RTX 3080 Laptop GPU, sm_86, 48 SMs, PyTorch 2.15.0+cu132, CUDA 13.2 and Triton 3.9.0. Qwen/Qwen2.5-1.5B revision `8faed761d45a263340a0528343f099c05c9a4323` resolves to weight blob `8bff19ad30d83352b41b698b3a39904f966f62029771306387e57cb4b2664073`. Salesforce/wikitext revision `b08601e04326c79dfdd32d625aee71d232d685c3` supplies wikitext-2-raw-v1. The first 512 rows of each split are joined with double newlines and tokenized without added specials. The 2,049 train IDs and 1,025 test IDs match V3 and V4 exactly. No 256-ID substring overlaps. Only 2,048 train inputs enter weight and threshold calibration. Evaluation uses four independent causal windows with 256 next-token targets each.

Every block contributes Q, K, V, O, gate, up and down. The 196 matrices contain 1,310,195,712 weights. Embedding, tied head, biases and norms remain FP16. W4 uses the V4 train-second-moment weighted error minimum over nine clip multipliers from 1 to 0.8, symmetric codes −7…7 and one FP16 scale per 128 inputs. Storage totals 675,569,664 bytes at 4.125 bits/weight. All 196 packs were round-tripped. The trace includes hashes, nibble witnesses and scale counts.

Normal and Cool compare absolute SwiGLU output directly against one scalar per layer. Train-only lower order statistics at 65% and 75% come from histograms over 18,350,080 half magnitudes per layer. Ties are retained. Normal thresholds span 0.02035522–0.23291016, Cool 0.03182983–0.31860352. Realized train retention averages 35.0134% and 25.0112%. All 56 thresholds, ranks, tie and below counts are in `thresholds`. There is no test-based budget correction.

## Held-out quality and ternary boundary

| Arm | Raw PPL | KL Dense → arm | KL Full → arm | T* | PPL at T* |
| --- | --- | --- | --- | --- | --- |
| Dense FP16 | 15.30018646 | 0.000000000 | — | 1.0097004 | 15.2966164 |
| Full W4 | 17.94223410 | 0.178338198 | 0.000000000 | 1.0117002 | 17.9359128 |
| Normal | 19.94862100 | 0.243374883 | 0.089522882 | 1.0246530 | 19.9171147 |
| Cool | 21.91767565 | 0.327756368 | 0.187610936 | 1.0360515 | 21.8418793 |
| GPTQ ternary | 136.32942279 | 2.341340645 | — | 0.9435630 | 134.1410381 |
| GPTQ + W4 boundaries | 84.55018759 | 1.836655176 | — | 0.9261253 | 82.4224928 |

Quality follows V4's decoded-operator protocol with FP16 fused matmuls and the V5 Triton threshold epilogue. Quality uses an independent full causal trajectory for each arm. The packed-kernel fidelity test below directly measures deviations. PPL is exp(mean NLL), KL is nats per target over the full vocabulary. T* is an in-sample diagnostic fitted independently per arm or draw across all 1,024 test targets. Safeguarded Newton solves for inverse temperature from centered softmax moments. Replay checks each update, convexity, raw loss agreement and stopping criterion.

The ternary fit took 9.165 s of cumulative GPTQ work including transfers. It rotates input groups and weights by orthonormal Hadamard-128. For each distinct layer input the full train Gram matrix receives 1% mean-diagonal damping. Reversed Cholesky gives G = U Uᵀ, with R = U⁻¹ and G⁻¹ = Rᵀ R. Each 128-column panel refits a scale with six iterations. A warp quantizes columns serially to −s, 0, +s and propagates (wᵢ − qᵢ)/Rᵢᵢ along row i of R. Matrix updates propagate residuals to all later panels. Two physical bits plus scales encode the log₂(3) ≈ 1.585-bit alphabet. Folded inverse rotations give effective FP16 weights for scoring.

Replacing all seven projections in layers 0, 26 and 27 alone cuts ternary PPL by 37.98%. Both arms substantially improve on V4's diagonal-only 10,561.77. The protected result is still 4.71× Full W4 PPL. This PTQ rescue remains incomplete.

### Six matched shuffled-null endpoints

| Budget | Metric | Active | Null mean | Minimum | Maximum | Wins | Rank p | Holm p |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 35 | ppl | 19.9486210 | 12081.926786 | 2540.229788 | 95477.827352 | 600/600 | 1/601 | 6/601 |
| 35 | kl | 0.2433749 | 6.547857 | 5.179240 | 8.741009 | 600/600 | 1/601 | 6/601 |
| 35 | scaled | 19.9171147 | 3162.507761 | 1523.729807 | 7105.337581 | 600/600 | 1/601 | 6/601 |
| 25 | ppl | 21.9176756 | 63545.578346 | 11695.824500 | 466040.984968 | 600/600 | 1/601 | 6/601 |
| 25 | kl | 0.3277564 | 8.200276 | 6.649340 | 10.289633 | 600/600 | 1/601 | 6/601 |
| 25 | scaled | 21.8418793 | 7540.581742 | 4185.294500 | 14743.453987 | 600/600 | 1/601 | 6/601 |

Each draw permutes the actual threshold mask's neuron labels independently at every layer. Applying the same permutation to all rows preserves per-token counts, within-layer intersections and unions exactly. Both budgets share permutations. This is a structured shuffled control. V4 used independent token priorities. Random FP64 keys are sorted only in the null generator, outside the router. Seeds are 325500000 + 100 × zero-based chunk offset + layer for offsets 0, 200, 400. The trace stores permutation hashes, token-count hashes, losses, KL and objective paths. Every shuffled trajectory recomputes attention and MLP states in batches of eight. No cached trajectory supplies multiple draws.

The KL test uses Dense as reference per V4. Full-first KL gates Normal separately. Each raw rank is (1 + number of null metrics ≤ active)/601, including ties against the active arm. Holm takes running maxima of sorted p multiplied by 6, 5, …, 1, capped at one. Floors are 1/601 = 0.001663894 and 6/601 = 0.009983361. Exact ranks assume exchangeability under this conditional randomization null. These are not population confidence statements.

**Runtime limitation.** Computing the 1,200 causal trajectories and moment caches took 197.131 s, including intermediate checkpoints. The under-15 s result applies only to the fast CPU replay of saved sufficient statistics. It loads the trace, validates budgets, replays Newton updates, reconstructs all endpoints and recomputes ranks and Holm. The initial successful replay took 0.101757 s as recorded in `verify_v5.log`.

## Packed projection timing

All timings use CUDA Graphs with the first B dense held-out rows per layer for QKV, O and gate/up. Gate/up directly feeds activation and down. Scope excludes attention, residuals, normalization, embeddings and the head. Separate FP16 and W4 residency windows each warm for at least two seconds per batch. The dense baseline uses cuBLAS with the same QKV and gate/up output fusions and a dense SwiGLU epilogue. The W4 graphs load uint32 words containing eight nibbles. B=1 uses eight 16-output stripes per 128-column tile with FP32 vector reductions, split 16 for small outputs and 2 for gate/up. Batched paths unpack adjacent outputs into FP16 tensor-core dot products with FP32 accumulation, split 8 for small outputs and 1 for gate/up.

The epilogue evaluates SiLU(gate) × up, compares against τ, zeroes inactive rows, computes per-tile union and prefix ranks and reserves compact ranges with an atomic add. A counter reset precedes compaction. No top-k or PyTorch index-gather kernel is on the routing path. The multiply reads compact indices and masks the last partial tile. All sampled compact lists were compared to explicit nonzero unions. Full W4 bypasses compaction.

| B | Used % | FP16 ms | W4 dense ms | Sparse 35 ms | Sparse 25 ms | Used event ms | Speed × | EDP × |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 35 | 8.04449 | 3.75524 | 2.65137 | 2.81614 | 2.62978 | 3.03409 | 9.7812 |
| 2 | 35 | 8.28924 | 4.67028 | 3.78349 | 4.00099 | 3.74736 | 2.19090 | 5.0480 |
| 8 | 100 | 8.47980 | 4.25057 | 5.47066 | 5.29089 | 4.22722 | 1.99498 | 4.1904 |
| 32 | 100 | 10.18482 | 5.00317 | 7.28586 | 7.52774 | 4.97874 | 2.03567 | 4.2352 |

The fixed regime dispatch selects sparse for 1 and 2, dense for 8 and 32. B=1, 8 and 32 exceed 2.40×, 1.40× and 1.25×. Dense W4 beats Normal union at 8 and 32. Full W4 B=1 streams an effective 179.90 GB/s versus V4's 167.7, missing the 250 GB/s aspiration. This divides nominal packed bytes by wall time. It is not a DRAM counter. Separate windows can vary in clock and power. In particular Cool's B=1 full-stack time exceeded Normal's despite fewer active neurons.

### Batch-one isolation across 28 layers

| Scope | FP16 ms | Full W4 ms | Normal ms | Cool ms | FP16 / N | Full / N | Cool saving |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Multiply only | 2.404480 | 1.382150 | 0.408438 | 0.322185 | 5.887019 | 3.383992 | 21.11777% |
| SwiGLU through down | 2.480496 | 1.428967 | 0.493903 | 0.420668 | 5.022229 | 2.893211 | 14.82799% |
| Gate/up through down | 6.859029 | 3.057515 | 1.945157 | 1.865308 | 3.526209 | 1.571860 | 4.10499% |

V4 core Normal was 0.639107 ms, routed Normal 1.993414 ms and routed Full 1.271844 ms. The 0.638× comparison concerns routed down alone. V4 did not publish an isolated gate/up-through-down baseline. V5 routed Normal minus prepared core is 85.47 µs across all layers versus V4's 1,354 µs. This difference includes the activation and independent window variation. Routed down beats the 1.6× W4 objective, and the complete MLP beats 1.50× versus FP16. The required Cool reduction misses by 0.17201 percentage points. Normal and Cool timing taps retain only 22.156% and 14.109% at B=1. These first-token results should not be extrapolated to the full token distribution or compared as fixed-count V4 workloads.

### Union law and measured coverage

| Budget | B | Beta-binomial % | All test groups % | Min % | Max % | Timing taps % |
| --- | --- | --- | --- | --- | --- | --- |
| 35 | 1 | 35.0000 | 36.4863 | 12.3103 | 65.0335 | 22.1560 |
| 35 | 2 | 55.2772 | 55.5127 | 25.6362 | 83.8951 | 42.3665 |
| 35 | 8 | 90.7409 | 91.9804 | 69.6875 | 99.2188 | 89.6445 |
| 35 | 32 | 99.4566 | 99.8530 | 96.7188 | 100.0000 | 99.9151 |
| 25 | 1 | 25.0000 | 27.1922 | 6.3839 | 59.1183 | 14.1087 |
| 25 | 2 | 41.7120 | 43.2873 | 16.0268 | 76.9643 | 29.1004 |
| 25 | 8 | 80.2067 | 83.1998 | 48.6607 | 96.6853 | 77.7164 |
| 25 | 32 | 97.2880 | 99.2508 | 92.6674 | 100.0000 | 99.1980 |

The beta-binomial prediction is 1 − ∏ᵢ₌₀…ᴮ⁻¹ ((1−p)κ+i)/(κ+i) with κ fixed at 8.2 and p the nominal fraction. The measured counts cover all 28 layers and 1,024/B disjoint groups per layer of each active causal arm. V4 fixed-k Normal unions of 90.84% and 99.77% at 8 and 32 are historical comparators. Absolute train thresholds permit realized budgets to shift with the data.

### Paired read and energy accounting

| B | Pairs | Fixed ms | Read ms | Paired Δ | Read tax | FP16 / used W | FP16 / used J |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 141 | 2.643446 | 2.651367 | +0.29963% | 0.008152% | 79.758 / 75.050 | 0.641608 / 0.199025 |
| 2 | 112 | 3.665480 | 3.783488 | +3.21944% | 0.008379% | 80.051 / 76.107 | 0.663566 / 0.287999 |
| 8 | 84 | 4.204835 | 4.250568 | +1.08763% | 0.006146% | 79.477 / 75.453 | 0.673943 / 0.320850 |
| 32 | 83 | 4.945195 | 5.003172 | +1.17239% | 0.005389% | 79.904 / 78.174 | 0.813808 / 0.391162 |

Each pair alternates execution order within one 50 ms sample period. Both replay the same regime-selected graph. Read-on reloads the published word and looks up the graph, fixed reuses the snapshot and preselected graph. This isolates a host snapshot with a fixed regime. The controlled load below exercises actual state changes. 0 pairs crossed an epoch and were excluded. The worst mean direct read fraction is below 0.1%. It excludes sampler thread work. The paired wall criterion includes synchronized events, host scheduling and GPU variation. At B=2 mean CUDA events are 3.747363 vs 3.640605 ms, so the wall gap cannot be ascribed solely to the host read. The +1.5% limit still fails.

Energy is mean(step seconds × corresponding NVML W), EDP is mean energy × mean wall. The B=1 gain clears 5×. The 20 Hz power feed has lag and repeated values across neighboring steps. Treat energy and EDP as estimates.

## Numerical integrity

| B | Max local rel-L2 | Fusion rel-L2 | Full KL | Normal free | Normal frozen | Cool free | Cool frozen |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 0.0003234882 | 0.0 | 0.002308061 | 0.000892381 | 0.000675440 | 0.000457284 | 0.000403421 |
| 2 | 0.0002903367 | 0.0 | 0.001060234 | 0.006484367 | 0.000525849 | 0.029578408 | 0.000206050 |
| 8 | 0.0002484987 | 0.0 | 0.000274967 | 0.032047560 | 0.000153799 | 0.048062666 | 0.000067132 |
| 32 | 0.0002326168 | 0.0 | 0.000092649 | 0.018785781 | 0.000084739 | 0.080380104 | 0.000144481 |

All 112 layer/batch records include Q, K, V, O, gate, up and three down paths against FP32 on the identical inputs and decoded weights with TF32 disabled. The maximum is L9 O at B=1. Concatenated separate projections and fused outputs agree to zero relative L2. Live Hermitian paired-RoPE XOR succeeded on 160/160 cases at positions 4,095 and 1,000,000 on the 4×4 and 8×8 grids, with FP64 features and FP32 LUT routing.

Logit KL uses the first B held-out tokens through all 28 causal blocks and the tied output head. Each entry averages KL(FP32 W4 reference ∥ packed kernel) across those positions. The FP32 shadow either rethresholds its own activations or freezes the actual kernel's masks. The largest mean occurs at B=32 Cool with fresh decisions. The largest individual KL there is 0.703265 at zero-based position 27. The frozen comparison greatly reduces sparse discrepancies. Full W4 alone still misses 0.001 at 1 and 2. The deployed paths alone are below 0.001 at 1, 8 and 32, but B=2 Normal fails. No √28 bound or layer exclusion is used.

## Diode-coupled SEIG-5

Start was 57°C after 0.000 s of precooling. The diagonal Woodbury–Schur state observes GPU °C / 75, VRAM MiB / 8192, power W / 80, SM MHz / 2100 and utilization percent / 125. Temperature updates every tick. Two more observations minimize the largest posterior variance then the trace. Entry uses the largest posterior mean plus one standard deviation ≥0.98 and exit ≤0.92, with direct overrides at 72°C or 3,600 MiB. Pauses start at 78°C until ≤75°C.

The controlled 3 s tensor-core burst followed steady samples [35,47), used [47,107) for load and [107,187) for recovery. Normal issued four 3,072-square FP16 products per group and Cool three. Counts were 186 and 234 groups. The steady GPU was 58°C. Entry at sample 77 was power-led at 65°C, score 1.005673. Exit at 118 was 62°C, score 0.915824. Dwell was 41 ticks. Later, sample 427 provided a diode-led entry at 70°C, score 0.989277 while the power component was 0.9305. The first 72°C sample was 715, 14.480 s later. Across the trace the live edges were [77, 118, 427], with 0 single-tick reversals.

## Guard, observability and verification

`./run_v5.sh` executed the requested host guard with `--exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 360`, CUDA device 0, offline Hugging Face, expandable allocator segments and the isolated aletheia-gpu interpreter. Preflight observed 12.82 GiB available and 2 MiB used on the idle GPU. One worker ran for 283.900 s. Peak allocated, reserved and sampled device memory were 2563.6719, 2722.00 and 2967.00 MiB. Exit allocation was 0 bytes and post-context nvidia-smi was 2.0 MiB.

The 20 Hz thread recorded 5549 samples, peak 78°C, 30 paused samples and longest gap 367.979 ms. No sampled throttle mask intersected 0xc8. NVML supported event bits 0xf19c allowed the Xid watch 0x8. No Xid was observed. ECC event bits were unavailable on this GPU, so no independent ECC count can be certified. The mask covers hardware slowdown, thermal slowdown and power-brake signals. Sampling cannot exclude events between ticks.

Run `./verify_v5.sh` in this directory. It hides CUDA, compares complete stdout of `-I -B`, `-I -O -B` and `-I -B -W error` and writes `r4_v5.json`. All three outputs matched. AST checks found zero bare asserts. Each mode caught 53/53 in-memory faults without using a checksum to detect the mutations. These cover split leakage, bit packing, Cholesky metadata, thresholds, budgets, loss paths, XOR, telemetry, interlocks, dispatch and timing. Full names and rejection reasons appear under `faults`. The replay validates evidence and rederives decisions. It cannot reconstruct unsaved logits, GPU execution or missing sensor samples. Gate 4 passes on the specified sampled mask, cleanup and three-mode audit.

* Trace SHA-256 `fff8a74147f146fd1ac0ae424f165790673d2e4178f703ff6632e3c359ee56d7`
* CPU stdout SHA-256 `2fd17daf52a924b6972182d11b83f3cae30a3f2dfac6d3a35b35b82374fe4ea1`
* Source hashes, thresholds, arithmetic witnesses, window observations, timing pairs, sensor history and all 1,200 shuffled outcomes are in `replay_v5.json`. The launcher refuses to overwrite it.
