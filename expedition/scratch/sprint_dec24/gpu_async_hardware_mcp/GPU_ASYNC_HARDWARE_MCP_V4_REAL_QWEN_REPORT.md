# LPI-325d · Qwen2.5-1.5B on RTX 3080 Laptop · V4

**Overall FAIL.** W4 kept the base healthy. Active routing beat every shuffled draw even after temperature fitting. The 100-draw design cannot establish Holm-adjusted significance below 0.01. The sparse core saved time at batch one, but routing consumed the savings. The full stack missed the wall and energy-delay thresholds at every batch size.

| Locked gate | Verdict | Binding evidence |
|---|---|---|
| KG-325d-1 | **PARTIAL** | Full/Dense 1.1726. Normal/Full 1.1307, with KL(Full ∥ Normal) 0.111511 satisfying the 0.25 alternative. Raw rank p = 1/101. Holm across six tests = 6/101. No corrected pass. |
| KG-325d-2 | **FAIL** | Normal wall gains 1.871×, 1.250×, 1.122× against 3.0×, 2.5×, 2.5×. EDP gains 3.576×, 1.590×, 1.297× against 4×. B=1 routed down speed 0.638× against 1.5×. Pair overhead and read tax pass. |
| KG-325d-3 | **FAIL** | Two transitions and zero one-tick reversals. Cool PPL +16.56%. Routed down wall fell only 5.49%, 5.74%, 1.42% against 15%. Local kernels and XOR pass. The 28-block error bound fails. |
| KG-325d-4 | **PASS** | 2467 device samples, no 0xc8 bits. Peak NVML 2917.00 MiB. Exit 0 B, post-exit 2.0 MiB. Three isolated modes matched and caught 33/33 planted faults. |

All four gates are mandatory. PARTIAL earns no waiver. Results below use batch order 1, 8, 32.

## Model and split

One offline run used `Qwen/Qwen2.5-1.5B` revision `8faed761d45a263340a0528343f099c05c9a4323` and `Salesforce/wikitext` revision `b08601e04326c79dfdd32d625aee71d232d685c3`, configuration `wikitext-2-raw-v1`. Resolved weight blob ID was `8bff19ad30d83352b41b698b3a39904f966f62029771306387e57cb4b2664073`. Both split identities and token arrays match the V3 trace byte for byte after JSON decoding. The tokenizer uses the first 512 rows of each split joined by double newlines without special tokens. Train supplies 2,048 input positions. The 1,025 test IDs give four independent causal windows of 256 inputs and the next 256 targets shifted by one. No shared 256-ID substring was found. Calibration finished before test evaluation.

All 28 blocks use Q, K, V, O, gate, up and down. The embedding and tied output head, biases and norms stay FP16. The 196 projections contain 1,310,195,712 weights. Each group of 128 has a half scale and 128 symmetric codes from −7 to +7. Two adjacent output codes share a byte with offset seven. That costs 4.125 bits per weight or 675,569,664 bytes. All 196 code arrays and dequantized matrices passed exact round trips on device. Replay checks the counts and saved nibble witnesses, with packed and scale hashes per matrix.

The fixed RTN rule chooses the least train-activation-weighted squared error per group over nine clipping factors from 1.00 down to 0.80 in 0.025 steps. No scheme was selected on test. Column norms come from each decoded down weight. Every token selects the largest unsorted k values of |SiLU(gate) × up| times that norm. The mask operates only on the 8,960 down inputs. Normal keeps 3,136, Cool keeps 2,240. No input permutation or explicit full sort is used. Shuffling uses independent uniform priorities per layer and token, equivalent in distribution to randomly assigning ranks, with seed 325400000 + 100 × draw + layer. The same draw ID couples budgets. All layers rerun on each arm's own hidden states.

## Held-out quality

PPL is exp(mean token NLL). KL is in nats per target with Dense as the first argument unless marked Full. The causal runs decode the packed operators for FP16 linear algebra. Latency uses the packed kernels separately. Dense PPL was 15.30018646 against 15.29926 in V3. The target arrays match exactly. V4 processes the test separately and projects all 1,024 logits rows together, so the floating-point results differ slightly.

The full W4 limit is min(18.4, 1.20 × Dense) = 18.360224. Normal exceeds the +10% PPL target by 3.07 percentage points. Its KL to Full passes. Its KL to Dense is 0.266502 and would exceed 0.25 if Dense were used as comparator.

Null columns show arithmetic means of draw-level metrics. The sweep uses one draw outside 25% and 35%. At 100% every shuffle necessarily keeps all channels, so the active value is the exact null identity without a separate draw.

| Kept % | Draws | PPL | KL Dense | KL Full | T* | PPL at T* | Null PPL | Null KL | Null T* | Null PPL at T* |
|---|---|---|---|---|---|---|---|---|---|---|
| 15 | 1 | 32.31824 | 0.776514 | 0.663332 | 1.04878 | 32.08986 | 107221.52945 | 8.802159 | 1.79309 | 14691.03212 |
| 20 | 1 | 25.89930 | 0.526899 | 0.413472 | 1.03873 | 25.79119 | 105183.99088 | 8.788389 | 1.80858 | 11612.50712 |
| 25 | 100 | 23.64377 | 0.409894 | 0.265065 | 1.03246 | 23.57579 | 60362.41391 | 8.180480 | 1.77230 | 7661.71743 |
| 35 | 100 | 20.28546 | 0.266502 | 0.111511 | 1.02319 | 20.25682 | 12122.94106 | 6.612645 | 1.56966 | 3152.67557 |
| 50 | 1 | 18.76429 | 0.206149 | 0.037035 | 1.01373 | 18.75513 | 453.83081 | 3.539622 | 1.22142 | 365.41390 |
| 70 | 1 | 18.07939 | 0.183276 | 0.005327 | 1.01119 | 18.07355 | 68.42552 | 1.647425 | 1.09085 | 66.24017 |
| 100 | 0 | 17.94098 | 0.178338 | 0.000000 | 1.01172 | 17.93465 | 17.94098 | 0.178338 | 1.01172 | 17.93465 |

Dense T* = 1.009700, giving PPL 15.296616. Temperature fitting is an in-sample diagnostic on the held-out logits, separate from weight calibration. It fits a single inverse temperature β = 1/T per arm or draw over all 1,024 targets. The objective is convex. A safeguarded Newton search uses the mean softmax logit minus the target logit for the derivative and mean softmax variance for curvature. Maximum absolute final derivative was 1.98e-06. Replay checks raw loss agreement, convexity, derivatives and the fitted ranking. This comparison controls a global scalar temperature. It does not exclude all distributional confounding.

### Anti-null audit

The minimum null is the hardest draw to beat. Reductions use 1 − Active/Null. Holm covers the two budgets times raw PPL, KL and scaled PPL. No draw was dropped.

| Kept % | Metric | Wins | Min null | Max null | Worst reduction | Vs mean | Rank p | Holm |
|---|---|---|---|---|---|---|---|---|
| 35 | ppl | 100/100 | 4076.31691 | 36906.97296 | 99.5024% | 99.8327% | 0.00990099 | 0.05940594 |
| 35 | kl | 100/100 | 5.68584 | 7.83745 | 95.3129% | 95.9698% | 0.00990099 | 0.05940594 |
| 35 | scaled | 100/100 | 1750.60682 | 5134.83608 | 98.8429% | 99.3575% | 0.00990099 | 0.05940594 |
| 25 | ppl | 100/100 | 13960.71849 | 173210.98084 | 99.8306% | 99.9608% | 0.00990099 | 0.05940594 |
| 25 | kl | 100/100 | 6.94632 | 9.36011 | 94.0991% | 94.9894% | 0.00990099 | 0.05940594 |
| 25 | scaled | 100/100 | 4364.16961 | 12706.72882 | 99.4598% | 99.6923% | 0.00990099 | 0.05940594 |

The one-sided finite randomization rank p is (1 + count of nulls ≤ Active)/101, following V3. This is exact under the exchangeable-rank null, conditional on the fixed evaluation design. It is not a corpus-level confidence interval. The preregistered raw p < 0.01 passes along with 90% PPL reduction and 80% KL reduction. The brief additionally asks for Holm correction. Even a two-test family as in V3 yields 2/101 = 0.019802. The six-test value 0.059406 misses 0.01. Treating the repeated comparisons to one fixed Active as independent paired sign tests would change the hypothesis.

### True ternary companion

The groupwise 128-point orthonormal Hadamard transform precedes ternarization. The train-only second moments of rotated inputs give a diagonal Hessian metric with 1% damping. Six scale updates minimize weighted error at the current threshold. This is the diagonal variant, without Cholesky error feedback. The three levels have log₂(3) ≈ 1.585 bits of alphabet capacity. Physical packing uses two-bit codes plus a half scale, or 2.125 bpw. All 196 ternary code round trips passed. The inverse rotation is folded into FP16 effective weights for quality evaluation. One shuffled draw per sparse budget is descriptive.

| Kept % | Arm | PPL | KL Dense | T* | PPL at T* |
|---|---|---|---|---|---|
| 100 | Full | 10561.76527609 | 6.52919409 | 1.49246524 | 4362.02630034 |
| 35 | Active | 12606.21886152 | 6.74630533 | 1.53884612 | 4334.97782994 |
| 35 | Null | 228456.20310498 | 9.72371006 | 1.96357542 | 12507.98893469 |
| 25 | Active | 15266.29482005 | 6.90762215 | 1.56366946 | 4739.44392490 |
| 25 | Null | 157217.14197809 | 9.35396493 | 1.90791197 | 12195.96375060 |

Full ternary already collapses on these pretrained weights. Temperature fitting leaves PPL above 4,000. This establishes the failure of this PTQ recipe only. No QAT model or alternative ternary training run was measured.

## CUDA Graph projection stack

Each replay covers all 196 real matrices using the first B held-out dense input rows per tap. QKV (1,536 → 2,048) and gate/up (1,536 → 17,920) are concatenated along output channels. Dense uses the same fusions. QKV, O and MLP inputs come from the reference forward pass. The gate/up output feeds SwiGLU and down directly. These projection timings exclude attention, residuals, normalization, embedding and the vocabulary head.

The W4 kernel splits K eight ways for outputs up to 2,048, reduces FP32 partials, and uses a single partition for the large gate/up output. B=1 uses a vector reduction. B=8 and 32 use FP16 tl.dot with FP32 accumulation. Offline sm_86 PTX inspection found mma.sync for both batched paths. The SwiGLU kernel fuses activation and score generation. Unsorted top-k selection is a separate GPU operation. The one-token kernel directly gathers selected input rows of the packed weight. At larger B the router scatters token masks, compacts the union with a prefix sum and atomic offsets, then feeds a shared tensor-core multiply with masked activations. Storage uses exactly 70 groups. A final partial union tile is masked.

Dense and packed graphs use separate residency windows to stay below 4,096 MiB. Each batch and residency phase warms for at least two seconds. Normal, Cool and Adaptive are paired against fixed random priorities at the same budget. The replay order alternates A/B and B/A with one published word and a 50 ms boundary check. Graphs reuse the held-out taps and random tables. Timing Null is a cost control, separate from the 100 quality draws. No timing pairs crossed the epoch boundary. Dense and Full use separate unpaired windows.

Wall is synchronized host time including dispatch and CUDA event recording. Estimated energy per step is the mean of each step duration multiplied by its NVML power sample. EDP multiplies this mean energy by mean wall time. Power is sampled at 20 Hz, so paired steps share a reading. Window transients can bias these estimates. In particular B=32 Full averaged only 33.45 W after recovery. Its EDP estimate is retained and should be interpreted cautiously.

| B | Policy | Steps | Wall ms | Event ms | W | J/step | Speed × | EDP gain × | Read tax | vs null |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | Dense | 124 | 8.08494 | 8.06629 | 79.972 | 0.646568 | 1.0000 | 1.0000 | 0.0054% | — |
| 1 | Full | 187 | 4.02767 | 4.01046 | 79.892 | 0.321778 | 2.0073 | 4.0335 | 0.0101% | — |
| 1 | Normal | 60 | 4.32150 | 4.30861 | 78.269 | 0.338237 | 1.8709 | 3.5763 | 0.0071% | -0.479% |
| 1 | Null35 | 60 | 4.34231 | 4.32469 | 78.268 | 0.339865 | 1.8619 | 3.5421 | 0.0109% | — |
| 1 | Cool | 60 | 4.18374 | 4.16478 | 73.534 | 0.307648 | 1.9325 | 4.0614 | 0.0136% | -0.249% |
| 1 | Null25 | 60 | 4.19419 | 4.17808 | 73.534 | 0.308415 | 1.9277 | 4.0412 | 0.0097% | — |
| 1 | Adaptive | 96 | 4.18400 | 4.16490 | 72.834 | 0.304739 | 1.9323 | 4.0999 | 0.0187% | -0.406% |
| 1 | NullAdaptive | 96 | 4.20107 | 4.17847 | 72.834 | 0.305982 | 1.9245 | 4.0666 | 0.0270% | — |
| 8 | Dense | 116 | 8.68811 | 8.62050 | 79.938 | 0.694512 | 1.0000 | 1.0000 | 0.0036% | — |
| 8 | Full | 135 | 5.58005 | 5.56692 | 79.823 | 0.445417 | 1.5570 | 2.4277 | 0.0042% | — |
| 8 | Normal | 37 | 6.95120 | 6.93268 | 78.536 | 0.545922 | 1.2499 | 1.5901 | 0.0089% | -1.749% |
| 8 | Null35 | 37 | 7.07498 | 7.05891 | 78.539 | 0.555663 | 1.2280 | 1.5349 | 0.0067% | — |
| 8 | Cool | 38 | 6.91068 | 6.87210 | 75.063 | 0.518737 | 1.2572 | 1.6832 | 0.0074% | -2.440% |
| 8 | Null25 | 38 | 7.08354 | 7.06522 | 75.061 | 0.531696 | 1.2265 | 1.6021 | 0.0090% | — |
| 8 | Adaptive | 61 | 6.88542 | 6.86640 | 73.550 | 0.506425 | 1.2618 | 1.7305 | 0.0123% | -3.062% |
| 8 | NullAdaptive | 61 | 7.10294 | 7.08142 | 73.552 | 0.522438 | 1.2232 | 1.6260 | 0.0123% | — |
| 32 | Dense | 98 | 10.30555 | 10.28838 | 79.884 | 0.823248 | 1.0000 | 1.0000 | 0.0035% | — |
| 32 | Full | 111 | 6.76453 | 6.74389 | 33.455 | 0.226305 | 1.5235 | 5.5420 | 0.0083% | — |
| 32 | Normal | 31 | 9.18441 | 9.15372 | 77.561 | 0.712353 | 1.1221 | 1.2967 | 0.0099% | +4.644% |
| 32 | Null35 | 31 | 8.77682 | 8.75588 | 77.558 | 0.680712 | 1.1742 | 1.4200 | 0.0067% | — |
| 32 | Cool | 30 | 8.96537 | 8.93687 | 76.476 | 0.685639 | 1.1495 | 1.3802 | 0.0120% | +3.955% |
| 32 | Null25 | 30 | 8.62425 | 8.60732 | 76.477 | 0.659557 | 1.1950 | 1.4915 | 0.0054% | — |
| 32 | Adaptive | 48 | 8.95327 | 8.92064 | 77.022 | 0.689595 | 1.1510 | 1.3741 | 0.0233% | +3.756% |
| 32 | NullAdaptive | 48 | 8.62916 | 8.60912 | 77.021 | 0.664630 | 1.1943 | 1.4793 | 0.0148% | — |

Adaptive chose Cool on every admitted timing pair. The separate ramp below exercised both states. The maximum routing overhead was +4.644% at B=32 Normal, inside +5%. The telemetry tax measures the host snapshot and graph decision divided by total wall, excluding the asynchronous sampler. Even the highest mean across all microbenchmarks was below 0.1%.

### Where the down-projection gain went

Routed includes activation, scoring, selection, compaction where needed and the multiply. Core reuses prepared activations and indices. Each row covers 28 down projections. The routed row governs the gate.

| B | Scope | Full ms | 35% ms | 25% ms | Full/35 × | Full/25 × | 35→25 drop |
|---|---|---|---|---|---|---|---|
| 1 | Down | 1.271844 | 1.993414 | 1.883885 | 0.6380 | 0.6751 | 5.495% |
| 1 | Core | 1.300277 | 0.639107 | 0.484904 | 2.0345 | 2.6815 | 24.128% |
| 8 | Down | 1.836613 | 3.761286 | 3.545280 | 0.4883 | 0.5180 | 5.743% |
| 8 | Core | 1.796199 | 2.066733 | 1.864161 | 0.8691 | 0.9635 | 9.802% |
| 32 | Down | 2.174927 | 4.955632 | 4.885055 | 0.4389 | 0.4452 | 1.424% |
| 32 | Core | 2.040806 | 3.087721 | 2.883735 | 0.6609 | 0.7077 | 6.606% |

The B=1 multiply alone cleared 1.5× and 15%. At 35%, adding the router changed the measured time from 0.639 to 1.993 ms. The corresponding Full path took 1.272 ms. This erases the useful core saving. At larger batches the active union also leaves little weight traffic to skip.

The following counts cover every layer and every contiguous group of B test rows in the causal W4 run. They measure the fraction of the 8,960 inputs with any nonzero routed activation. Timing uses the first B reference taps instead. The trace separately records the executed union at those taps.

| B | Budget % | Groups | Mean union | Skipped | Min union | Max union |
|---|---|---|---|---|---|---|
| 1 | 35 | 28672 | 35.0000% | 65.0000% | 35.0000% | 35.0000% |
| 1 | 25 | 28672 | 25.0000% | 75.0000% | 25.0000% | 25.0000% |
| 8 | 35 | 3584 | 90.8353% | 9.1647% | 80.3683% | 96.2388% |
| 8 | 25 | 3584 | 80.1890% | 19.8110% | 66.6295% | 88.8058% |
| 32 | 35 | 896 | 99.7736% | 0.2264% | 97.6228% | 100.0000% |
| 32 | 25 | 896 | 98.7540% | 1.2460% | 93.6607% | 99.9665% |

## One isolated SEIG-5 stress cycle

The cycle was fixed before measurement. After two seconds idle it recorded baseline [2171, 2182), a 2.5 s sustained B=32 adaptive load [2182, 2232), then three seconds of recovery [2232, 2292). It used 63 Normal steps and 192 Cool steps. The V3 five-channel filter selects three observations per tick and uses the maximum posterior mean plus one standard deviation. The Schmitt thresholds are 0.98 and 0.92. GPU temperature at or above 72°C or VRAM at or above 3,600 MiB also requests Cool.

The live edges were [2194, 2259]. At 2194 the raw temperature reached 73°C with posterior upper value 0.913775. The temperature override triggered entry before the upper threshold. At 2259 the upper value was 0.917743 and the GPU was at 70°C. This gave 65 ticks of dwell, two transitions and no one-tick reversal. A separate CPU reconstruction using only the 0.98/0.92 band on the same recorded posterior gave edges [2207, 2259]. The live entry therefore cannot be attributed solely to crossing 0.98. This reconstruction is not a second load cycle.

## Numerical audit

All 84 layer/batch comparisons had zero unequal elements for both fused QKV and fused gate/up against unfused Triton. Held-out projection errors compare to FP32 linear algebra on the same decoded weights and selected FP16 activations with TF32 disabled. Maximum relative L2 by batch was 0.000323488, 0.000316206, 0.000241347, all below 0.0005. Live paired-RoPE Hermitian XOR passed 160/160 at positions 4,095 and 1,000,000 for the 4×4 and 8×8 grids. Replay checks FP64 features, FP32 scores and selected LUT rows.

The chain test runs 28 actual residual transformer blocks on the first B tokens, including causal attention. Each arm has its own continuous FP32 shadow using its native weights or decoded W4 values. Active masks are frozen to the executed path at each layer. The local chain error compares one full block against FP32 on the same incoming state. This is distinct from the projection-only kernel test. The chain bound uses 1.25 × √28 × RMS of those 28 block-local errors. Dense is the native FP16 baseline. Final error must be below Dense and within its own bound.

| B | Arm % | RMS local | Bound | Final | Max chain | Below Dense | In bound |
|---|---|---|---|---|---|---|---|
| 1 | Dense | 0.00275042 | 0.01819235 | 0.03042126 | 0.09925769 | — | no |
| 1 | 100 | 0.00058042 | 0.00383909 | 0.02066820 | 0.02156442 | yes | no |
| 1 | 35 | 0.00114699 | 0.00758665 | 0.03282513 | 0.03434146 | no | no |
| 1 | 25 | 0.00090056 | 0.00595667 | 0.01931492 | 0.01931492 | yes | no |
| 8 | Dense | 0.00115722 | 0.00765427 | 0.01873535 | 0.03058654 | — | no |
| 8 | 100 | 0.00055398 | 0.00366426 | 0.01202858 | 0.01373454 | yes | no |
| 8 | 35 | 0.00084452 | 0.00558596 | 0.01925046 | 0.02200914 | no | no |
| 8 | 25 | 0.00070495 | 0.00466279 | 0.01160458 | 0.01259998 | yes | no |
| 32 | Dense | 0.00096416 | 0.00637733 | 0.01038200 | 0.01281694 | — | no |
| 32 | 100 | 0.00104975 | 0.00694342 | 0.00737028 | 0.00770481 | yes | no |
| 32 | 35 | 0.00108374 | 0.00716825 | 0.01175685 | 0.01248611 | no | no |
| 32 | 25 | 0.00105384 | 0.00697049 | 0.00764116 | 0.00767328 | yes | no |

Normal exceeds the Dense final error at each B. Cool beats Dense but misses the random-walk bound. The block data include rounding, attention, nonlinearities and residual propagation. They do not isolate a single cast as the cause.

## Safety and replay

One guarded worker ran for 128.443 s on NVIDIA GeForce RTX 3080 Laptop GPU (sm_86) with PyTorch 2.15.0+cu132, CUDA 13.2 and Triton 3.9.0. The wrapper used the requested 12 GiB available-memory floor, GPU-idle requirement and 420 s timeout. The telemetry thread hard-stops on any 0xc8 bit. Peak allocated was 2662.6562 MiB, reserved 2684.00 MiB and sampled device-wide 2917.00 MiB. Peak sampled GPU temperature was 78°C, with 10 paused samples. The longest telemetry sample gap was 296.015 ms. Sampling cannot rule out shorter unobserved events. Worker allocation on exit was zero bytes and parent nvidia-smi reported 2.0 MiB.

Run `./verify_v4.sh` from this directory. It hides CUDA and uses the isolated aletheia-gpu interpreter in normal, optimized and warnings-as-errors modes. It compares complete stdout byte for byte before saving `r4_v4.json`. The audit checks the trace seal and live sources, reconstructs metrics from losses, moments, sensor states and per-step observations, and runs mutation tests without using the file hash to detect them. It does not rerun inference from weights or reconstruct unsaved logits.

* Trace SHA-256 `2c0c8f1ae35f0beb0ea86f0ad232a8b1207c251e6211364be21cdc5746c9d54f`
* CPU stdout SHA-256 `c3ab64e7af8b9b0d5c997c5f59be5b44f6e670cefb3c7413018634ecc2b6b1e1`
* Detected mutations (33) — exit allocation, post exit, peak, warmup, revision, test calibration, train leakage, test mismatch, scope, bad W4 nibble, W2 count, QKV parity, gate-up parity, union overflow, XOR, chain truncated, bad draw, null seed, matched budget, temperature slope, shuffled null swap, T* inversion, NVML 0x8, NVML 0x40, NVML 0x80, posterior, one-tick chatter, stress inversion, pair budget, pair order, epoch straddle, word drift, read tax.

The trace includes all 217 quality rows, fitted-temperature paths, 28-layer error vectors, union counts, graph timing observations, cycle boundaries and the sensor ring. The live launcher refuses an existing trace. The only live invocation used `./run_v4.sh`. No second GPU run was used to tune thresholds or select outcomes.
