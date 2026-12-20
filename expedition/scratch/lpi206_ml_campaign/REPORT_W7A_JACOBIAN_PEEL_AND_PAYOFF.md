# W7-A · What the MLP opposes and what survives 4-bit quantization

**The strongest evidence favors a shared sensitivity to attention directions on top of broad damping.** Holding RMSNorm2’s denominator fixed leaves mean gains of −0.39246, −0.22287 and −0.03000 on Qwen, Smol and Hone. A same-position write from another prompt draws even stronger opposition on Qwen and Smol. The observed gains do not identify token-specific erasure. In fact the residual difference grows on most tokens.

**Removing this component matters for predictions.** Simultaneously disabling the negative projection in the middle stack costs 1.995×, 1.807× and 3.169× the next-token KL of matched orthogonal edits. Mean final residual norms change little. **The proposed Muon + shell PTQ advantage fails here.** Standard AdamW has the lowest mean 4-bit KL. Shell-initialized AdamW has the highest clean and quantized accuracies.

[Probe](scripts/probe_w7a_jacobian_peel_and_payoff.py) · [Results with per-call and per-seed measurements](w7a_results.json) · [Receipt](RECEIPT_W7A.md) · [W6-B](REPORT_W6B_NEGATIVE_HOMEOSTASIS_ORIGIN.md)

## A · Live pretrained models

W6-B supplies the pinned local paths, exact token IDs and cuts. The probe re-encodes the same 16 W3-B prompts and checks native residual addition and MLP replay by tensor equality. Every live statistic below excludes position zero. Gains are averaged per token, then equally across middle calls. Counts describe a dependent panel of 10,432 token-call pairs.

| Model | Snapshot or release | Positions | Calls inclusive | Pairs | h top-16 energy, all → t≥1 |
|---|---|---:|---:|---:|---:|
| Qwen2.5-0.5B | 060db6499f32faf8b98477b0a26969ef7d8b9987 | 1–14 | 4–19 | 3,584 | 99.90% → 60.15% |
| SmolLM2-360M | f8027fd0eaeea54caa13c31d31b9fdc459c38b49 | 1–14 | 5–26 | 4,928 | 99.92% → 76.18% |
| Hone-0-v2-600Cell-Muon-125M | local release, six blocks used twice | 1–15 | 2–9 | 1,920 | 41.55% → 41.40% |

All-position energies come from [W6-B JSON](w6b_results.json), models → mid → all → k16_h_energy. Here we refit the uncentered right singular vectors of post-block h = x+a+m on t≥1 in each call. The low-energy tail premise depends sharply on token selection. Even on Qwen the refitted tail holds about 40% of energy. The basis itself depends on both writes.

### 1 · Where the negative sign enters

Let R(u) = √(mean(u²)+ε), F(u,s) = MLP(γ⊙u/s) and b = F(x,R(x)). Use ε = 10⁻⁶ for Qwen and Hone and 10⁻⁵ for Smol. Direct replay evaluates (u,s) at (x+a,R(x+a)), (x+a,R(x)) and (x,R(x+a)). Each gain projects F(u,s)−b onto a and divides by ‖a‖². The interaction is native minus frozen minus radial, the mixed finite difference of this two-factor experiment. Neg% counts strictly negative token gains.

| Model | Native | Neg% | Frozen | Neg% | Radial | Neg% | Interaction | Neg% |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Qwen | -0.402749 | 99.67 | -0.392460 | 99.33 | -0.001803 | 58.76 | -0.008486 | 46.07 |
| Smol | -0.233857 | 93.06 | -0.222869 | 91.90 | -0.004881 | 61.02 | -0.006107 | 47.87 |
| Hone | -0.022911 | 92.81 | -0.029995 | 93.85 | +0.004191 | 18.91 | +0.002894 | 5.57 |

Freezing the denominator preserves the negative sign in 45/46 call means. Smol call 24 is positive even natively (+0.15235, frozen +0.19846). The radial term and interaction reinforce opposition modestly on Qwen and Smol and weaken it on Hone. The frozen path retains γ and the input-dependent reference scale. The test isolates the denominator’s *change*. It cannot assign the effect to one learned matrix independently of the others.

### 2 · Does the MLP favor this token’s write?

For step t, measure vᵀ[f(x+tv)−b]/(t‖v‖²) along the actual write, a one-prompt cyclic shift at fixed position, a Gaussian draw and its projections outside and inside the top 16. All directions have norm ‖a‖ per token. Full-space results average seeds 7101–7104 plus 100 times the call index. The two subspace probes share the first draw. A column permutation of the decoded down projection uses seed 72000 plus the physical block index and is held fixed for both endpoints. It preserves the singular values, row norms and multiset of column norms.

| Model | Step | Scale | a | Rotated | Isotropic | Tail | Top-16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Qwen | 1 | native | -0.402749 | -0.420334 | -0.251889 | -0.255584 | -0.086618 |
| Qwen | 1 | frozen | -0.392460 | -0.413469 | -0.258234 | -0.262159 | -0.083533 |
| Qwen | 1 | frozen/permuted | -0.001347 | -0.000716 | +0.000289 | -0.000257 | +0.000455 |
| Qwen | 0.01 | native | -0.390132 | -0.421761 | -0.265450 | -0.269248 | -0.090039 |
| Qwen | 0.01 | frozen | -0.390104 | -0.420784 | -0.265430 | -0.269323 | -0.084439 |
| Qwen | 0.01 | frozen/permuted | -0.001371 | -0.001182 | +0.000245 | -0.000210 | +0.000531 |
| Smol | 1 | native | -0.233857 | -0.261517 | -0.155252 | -0.157014 | -0.049208 |
| Smol | 1 | frozen | -0.222869 | -0.251517 | -0.157466 | -0.159308 | -0.045774 |
| Smol | 1 | frozen/permuted | -0.000816 | -0.000055 | -0.000046 | -0.000084 | +0.000479 |
| Smol | 0.01 | native | -0.229949 | -0.262394 | -0.160428 | -0.162274 | -0.049994 |
| Smol | 0.01 | frozen | -0.225193 | -0.258666 | -0.160388 | -0.162300 | -0.045963 |
| Smol | 0.01 | frozen/permuted | -0.000436 | +0.000006 | -0.000022 | -0.000030 | +0.000501 |
| Hone | 1 | native | -0.022911 | -0.025209 | -0.010319 | -0.010384 | -0.013929 |
| Hone | 1 | frozen | -0.029995 | -0.027093 | -0.010945 | -0.011060 | -0.013197 |
| Hone | 1 | frozen/permuted | -0.000397 | -0.000001 | +0.000013 | +0.000098 | +0.000404 |
| Hone | 0.01 | native | -0.023543 | -0.026073 | -0.010746 | -0.010855 | -0.014508 |
| Hone | 0.01 | frozen | -0.025835 | -0.026184 | -0.010747 | -0.010887 | -0.012746 |
| Hone | 0.01 | frozen/permuted | -0.000234 | +0.000146 | +0.000006 | +0.000093 | +0.000384 |

**Closest to diagnostic (ii), with a broad negative background.** At frozen unit step the actual write has more negative gain than the tail in 14/16, 18/22 and 8/8 calls. The rotated write does so in 14/16, 20/22 and 8/8. Actual gain is more negative than rotated in only 3/16, 3/22 and 6/8. Hone’s small finite advantage for the actual write reverses at step 0.01. A single shift cannot establish a fixed attention subspace, and the probes do not match the entire attention covariance. Qwen and Smol show much weaker damping inside the top 16. Hone’s top and tail are closer.

W6-B’s swap held the **scoring axis** a fixed while changing the input. Here the scoring axis rotates with the write. Even f(x+v)−f(x) = −cv for c>0 yields a negative fixed-axis gap −c(‖a‖²−aᵀa′) for distinct equal-length writes, while both self-gains equal −c. This resolves the apparent conflict with W6-B’s 46 negative gaps.

### 3 · Trace and contraction are different tests

The table uses the analytic derivative at x under a frozen denominator. Let D = diag(γ)/R(x), g = W_gate Dx and u = W_up Dx. The differential is

    J_frz = W_down [diag(u ⊙ SiLU′(g)) W_gate + diag(SiLU(g)) W_up] D.

For a uniform direction in a rank-k orthogonal projector P, E[vvᵀ/‖v‖²] = P/k. The Hutchinson estimate therefore targets tr(PJP)/k. The full-space target is the mean eigenvalue. The tail target describes the compression to that subspace. The estimates are stochastic even though the directional derivative is analytic.

| Model | Weights | a | Rotated | Full | Tail | Top-16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Qwen | trained | -0.3900090 | -0.4207849 | -0.2654306 | -0.2693217 | -0.0844390 |
| Qwen | permuted | -0.0013815 | -0.0011951 | +0.0002441 | -0.0002098 | +0.0005318 |
| Smol | trained | -0.2251863 | -0.2587084 | -0.1603883 | -0.1623005 | -0.0459629 |
| Smol | permuted | -0.0004314 | +0.0000084 | -0.0000214 | -0.0000298 | +0.0005010 |
| Hone | trained | -0.0258040 | -0.0261869 | -0.0107470 | -0.0108868 | -0.0127448 |
| Hone | permuted | -0.0002323 | +0.0001469 | +0.0000058 | +0.0000932 | +0.0003834 |

Both full and tail mean estimates are negative in all 46 calls. Permuting the down columns moves the pooled estimates close to zero. This implicates correspondence of the input features and output columns. It leaves the separate roles of gate and up unresolved. The step-0.01 and analytic full-space means agree within 0.000001 in every model.

A scalar directional projection only sees the symmetric part of J. Even a negative definite symmetric part permits expansion of I+J through a sufficiently large skew part. For the **actual finite native** response r = m−b,

    ‖a+r‖²/‖a‖² = 1 + 2g_nat + ‖r‖²/‖a‖².

Mean ‖a+r‖/‖a‖ is 1.06690, 1.06682 and 1.03217. The fraction above one is 64.43%, 65.85% and 83.07%. These are direct counterexamples to global Euclidean contraction of the residual MLP map on this panel. Other metrics or local stability hypotheses remain open.

### 4 · Joint middle-stack intervention

At each edited call recompute a, m and f(x) on the current trajectory. Replace m by m−min(0,g_nat)a for t≥1. The orthogonal trajectory receives the same **per-call, per-token lengths** recorded from that run, applied along a seeded Gaussian projected off its own a and x (73000 plus call index). Checks enforce orthogonality, matching lengths and identical position-zero logits. All later layers and the native readout run normally. KL is D_KL(clean ‖ edited) in nats over the full vocabulary, averaged across noninitial predictors. Last-KL uses only each prompt’s last predictor. Ratios use the last block residual before final normalization and before Hone’s memory mixture.

| Model | Edit | KL | Last-KL | Norm/base | Max-ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Qwen | cancel_off | 0.21798645 | 0.28434329 | 1.01007681 | 1.25791257 |
| Qwen | orthogonal | 0.10928019 | 0.18408574 | 1.00477883 | 1.22551650 |
| Smol | cancel_off | 0.03727712 | 0.03321878 | 1.01038852 | 1.12767616 |
| Smol | orthogonal | 0.02062534 | 0.01046806 | 0.99552775 | 1.04924009 |
| Hone | cancel_off | 0.00036550 | 0.00048504 | 1.00634535 | 1.01936833 |
| Hone | orthogonal | 0.00011532 | 0.00011355 | 0.99990721 | 1.00286341 |

The edit exceeds null KL on 16/16, 15/16 and 16/16 prompts respectively. The largest **mean** norm increase is about 1.04%, with larger individual changes. Hone has the largest relative KL contrast and the smallest absolute effect. One orthogonal draw and a joint intervention cannot isolate individual layers or distinguish loss of useful computation from movement along a generally sensitive direction. KL measures predictive change, without establishing accuracy loss or a learned purpose.

## B · Superposed V=512 task

W6-B’s source uses d=32, two heads and shell initialization. W7-A uses the requested d=64 and four heads to retain head width 16 and the same RoPE, four pre-RMS blocks, packed QKV, 3d GELU intermediate and untied head. All eight runs use the W6-B language generator, a Zipf(1) draw mixed with a fixed successor edge at probability 0.35 after the first token, then the 12-token sequence repeated. Training uses the first 200 batches of 16 from each original 400-batch draw. Complete stream and validation digests match W6-B. Validation has 256 held-out sequences, seed 9200, and no exact sequence overlap. CE and accuracy cover all 23 next-token targets including the restart. Copy accuracy excludes the restart.

Both embedding initializations use the same Gaussian directions. Standard SD is 0.02 and shell radius is 8 at initialization only. Seeds 0 and 1 share their respective body, head and data across all cells. AdamW uses β=(0.9,0.95), peak rates 0.003 for block matrices and 0.007 elsewhere. Muon replaces the block matrix update with W5-A’s five Newton–Schulz steps, 0.95 Nesterov momentum and peak 0.022 times √max(1,rows/cols). QKV is one matrix. All use W6-B’s 15-step linear warmup and decay coefficient 0.1. Optimizer comparisons therefore include step-size differences.

### 5 · Geometry and task performance

Each cell averages two seeds and geometry averages all four blocks. Raw cosine includes all positions. The adjacent column excludes position zero. Centered subtracts the two separate noninitial layer means before cosine. The last four columns give finite noninitial gains along a on both paths, then frozen tail and isotropic gains over four matched draws each.

| Cell | CE | Acc | Copy-acc | Raw | t≥1 | Centered | Native | Frozen | Tail | Iso |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| AdamW_shell | 3.29834 | 0.46467 | 0.63583 | -0.05806 | -0.05864 | -0.07167 | -0.12105 | -0.11608 | -0.01400 | -0.01186 |
| AdamW_std | 3.31355 | 0.42544 | 0.63690 | 0.01276 | 0.01156 | -0.01405 | 0.47611 | 0.54157 | 0.00493 | 0.20055 |
| Muon_shell | 3.33452 | 0.43274 | 0.61523 | 0.02465 | 0.02278 | 0.03847 | -0.09177 | -0.04395 | 0.05703 | 0.07990 |
| Muon_std | 4.05075 | 0.31751 | 0.41069 | 0.20307 | 0.20457 | 0.10382 | 0.16163 | 2.73847 | -0.06404 | 0.75986 |

| Cell | Top-1 | Top-16 | Top-1(t≥1) | Top-16(t≥1) | Skew | Re/Im |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| AdamW_shell | 0.19315 | 0.66749 | 0.19170 | 0.66622 | 0.43701 | 6.86134 |
| AdamW_std | 0.31952 | 0.94494 | 0.31855 | 0.94483 | 0.45164 | 6.67753 |
| Muon_shell | 0.30108 | 0.69120 | 0.30245 | 0.69007 | 0.45800 | 2.40296 |
| Muon_std | 0.22614 | 0.87351 | 0.22694 | 0.87391 | 0.40570 | 2.97911 |

The first two energy columns fit uncentered post-block h on all positions. The next pair refits after dropping position zero. For each head M = W_O W_V, skew is ‖(M−Mᵀ)/2‖²_F / ‖M‖²_F and Re/Im is max|Re λ| / max|Im λ|, averaged after computing each head’s ratio. Nonzero eigenvalues are obtained from the smaller W_V W_O.

No cell reproduces a 99% first direction. Even the maximum across individual runs and blocks is below 45% for either position selection. AdamW_shell has the least concentrated mean residuals. Muon_shell lowers Re/Im but has higher top-1 energy than AdamW_shell. Its positive raw cosine and negative native gain coexist in **both seeds**. A pre-existing aligned component can outweigh the negative response. At d=64 only AdamW_shell has negative mean raw cosine and negative frozen random gains together. Comparing it with W6-B’s −0.150 requires accounting for the width and head count change. W6-B’s zero-decay control used V=128.

### 6 · Which precision allocation pays off?

W5-A’s full scope covers all block linear matrices and the vocabulary head. Embeddings, RMS gains and activations stay FP32. Each output row is rounded symmetrically at absmax/(2^(bits−1)−1) and dequantized. QK8 changes only L0’s Q and K rows to 8 bits. Cathedral5 changes all linears in L0 and L3 to 5 bits, keeping the head at 4 bits. The probe restores clean weights and verifies identical logits. KL compares each cell with its own clean distribution over all validation predictions.

| Cell | Full4 | QK8 | Cathedral5 | Full4-acc | QK8-acc | Cathedral5-acc |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| AdamW_shell | 0.00688878 | 0.00687838 | 0.00583546 | 0.46289 | 0.46281 | 0.46332 |
| AdamW_std | 0.00664366 | 0.00664360 | 0.00551834 | 0.42315 | 0.42323 | 0.42391 |
| Muon_shell | 0.01438784 | 0.01435942 | 0.00985978 | 0.42570 | 0.42570 | 0.42773 |
| Muon_std | 0.00940941 | 0.00909747 | 0.00555374 | 0.31437 | 0.31454 | 0.31360 |

**For lowest mean KL, choose AdamW_std. For highest measured accuracy, choose AdamW_shell.** The two AdamW cells exchange full-4b KL rank between seeds. Muon_shell has the largest KL under all three allocations in both seeds. Its Cathedral5 mean improves by 31.47% relative to full 4-bit but still exceeds standard AdamW’s unprotected KL. Cathedral5 improves KL in all eight runs. QK8 barely changes the AdamW means. L0/L3 protection adds 81,920 nominal weight bits versus 32,768 for QK8 (2 × 10d² versus 4 × 2d²), excluding scales. This comparison does not establish optimal allocation at a fixed budget.

| Cell | Seed | CE | Acc | Raw | Native | Frozen | Full4 | QK8 | Cathedral5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| AdamW_shell | 0 | 3.20599 | 0.46671 | -0.03802 | -0.09794 | -0.09467 | 0.00728470 | 0.00726991 | 0.00606837 |
| AdamW_shell | 1 | 3.39069 | 0.46264 | -0.07810 | -0.14415 | -0.13749 | 0.00649285 | 0.00648685 | 0.00560255 |
| AdamW_std | 0 | 3.30590 | 0.41984 | 0.05978 | 0.45402 | 0.52669 | 0.00645664 | 0.00645673 | 0.00550854 |
| AdamW_std | 1 | 3.32120 | 0.43105 | -0.03425 | 0.49820 | 0.55644 | 0.00683067 | 0.00683047 | 0.00552813 |
| Muon_shell | 0 | 3.35598 | 0.42782 | 0.01317 | -0.08596 | -0.03583 | 0.01306250 | 0.01302241 | 0.00788650 |
| Muon_shell | 1 | 3.31307 | 0.43767 | 0.03613 | -0.09759 | -0.05207 | 0.01571319 | 0.01569643 | 0.01183306 |
| Muon_std | 0 | 4.02053 | 0.31607 | 0.22047 | 0.03539 | 3.24441 | 0.00869960 | 0.00819657 | 0.00511571 |
| Muon_std | 1 | 4.08098 | 0.31895 | 0.18566 | 0.28788 | 2.23253 | 0.01011922 | 0.00999836 | 0.00599178 |

## SOP-25 × SOP-27 · T1–T4 bedrock table

T1 checks implementation and coverage. T2 changes the measurement or basis. T3 tests a counterfactual. T4 gives the deduction and its limit. Claims extending beyond the finite tests or stated identities remain **FALSE_BEDROCK_SUSPECT**.

| Claim | T1 · Coverage | T2 · Measurement | T3 · Counterfactual | T4 · Deduction and boundary |
|---|---|---|---|---|
| RMS rescaling causes opposition | Equality replay on 46 calls | Direct native, frozen and radial gains | Hold the denominator fixed or vary it alone | Mixed difference closes exactly by construction. The change of denominator is unnecessary for negative model means. |
| Damping is isotropic | Matched lengths, shared prompt positions | Full, top and tail at two steps | Rotate prompts and permute down columns | A scalar negative identity predicts equal gains. Probe means differ. A preferred set of directions is supported, its dimension is unidentified. |
| The MLP singles out this token’s write | Same 16 prompts in every call | Score along each write’s own axis | Actual gain is more negative in only 12/46 frozen finite comparisons | A scalar response already yields a fixed-axis swap gap. The claimed universal own-write advantage fails. |
| Negative trace implies contraction | Analytic SwiGLU differential | Compare normalized trace with actual finite stretch | Check whether the residual difference grows | The squared stretch identity includes a nonnegative response-energy term. Observed expansion falsifies global Euclidean contraction. |
| Negative feedback stabilizes final norm | Entire live forward and full vocabulary | KL, last prediction and pre-normalization norm | Remove only negative longitudinal response versus matched orthogonal edits | The removed vector has zero orthogonal component. Larger KL establishes directional sensitivity here. A norm-control purpose remains open. |
| Shell and Muon remove an outlier | Matched V=512, two seeds, four cells | Refit energy with and without t=0, measure OV spectrum | Exchange one factor at a time | No baseline 99% pillar exists here. The nonzero OV and VO spectra coincide by the rectangular determinant identity. Neither ratio determines residual energy. |
| Polar updates buy PTQ resilience | Same evaluation data and restored clean logits | Compare KL and accuracy | Full 4b, protected QK and protected endpoints | A lower Re/Im coexists with higher KL. Endpoints help both seeds at extra cost. No general optimizer or equal-budget law follows. |

## Verification and provenance

CPU only, offline, host_resource_guard with minimum 12 GiB. Three independent executions of the [script](scripts/probe_w7a_jacobian_peel_and_payoff.py) under the requested venv with `-I -B`, `-I -O -B`, `-I -B -W error` took 48.930 / 53.541 / 44.204 s wall respectively. All JSON bytes match. AST inspection found zero bare asserts. [Receipt](RECEIPT_W7A.md) records SHA-256 values. The JSON pins W6-B and the imported sources and records software versions, paths, token arrays, training digests, layer metrics and prompt KLs.

Live inference and projections use FP32 with FP64 geometry and reductions. The direct three-path measurements use native-sized MLP calls. For the direction sweep, linearity allows shared gate and up projections of x and v followed by scalar denominator correction, and vᵀW_down scores the hidden response directly. The maximum absolute per-token discrepancy against direct finite native and frozen a replay is below 2.42×10⁻⁶. All table decimals are rounded from stored results.
