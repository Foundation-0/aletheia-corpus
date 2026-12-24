# SOP-25 × SOP-27 | LPI-239 Tidepool Stage-3B v1.1 forensic why-peel

| Gate and surprise | T1 / T2 / T3 / T4 verdict | Exact mechanism and source | v2.0 intervention |
|---|---|---|---|
| G1 FAIL, 34.9609% | T1 HIT, T2/T3 engineering unlock, T4 open | `(O+R+P)/F` = 4.595/13.143 ms. Per-backward transpose and spherical optimizer. `kernels_avx512.hpp:45-51`, `optimizer.hpp:45-86`, `experiment.hpp:410-424`. | Cache packed transpose per update, SIMD the existing geometric optimizer, fuse reduction. |
| G2 FAIL, +3.0405 BPB vs AR | T1 exposure/pilot confounded, T2 HIT fixed-code logit restriction, T3 pressure useful, T4 conditional codec impossibility | CE + cosine, `l_b=16 c_b·z`. 60-dimensional centered logit family, 225/448 text supervision per wave. `model.hpp:437-465`, `codecs.hpp:12-35`, `experiment.hpp:51-62`. | Match supervision and geometric LR pilots, train proper CE and a parameter-neutral residual readout. |
| G3 FAIL, min erank 1.3533 | T1 HIT shared controller at init, T2 HIT learned projection compression, T3 PF hypothesis rejected, T4 open | First encoder `h=(.5+.25 s(Wg x+a·x))(1+.5 s(Wv x+b·x))`. Centered covariance, 95.33% leading share. `model.hpp:118-128,185-197`, `checks.hpp:11-54`. | Scale shared broadcasts and inject signed fixed-lift diversity into gated features, train with PR floor. |
| G4 PASS, W4 | T1 parity verified, T2/T3 preserve shell, T4 no wall | Equal 56,832 B, W4 BPB loss 6.83×/14.65× smaller than AR. `experiment.hpp:1021-1037`. | Keep G32 packing, row retraction and complete W4 guard for every variant. |
| G5 FAIL, 26/1024 certified | T1 early policy misses difficulty, T2 HIT loose global radius, T3 exact pairwise margin inversion, T4 conditional sharp boundary | `gap > 32 R κ`, true global logit-pair constant `16√2`, 2,122 wall site flips overall. `model.hpp:236-260`, `experiment.hpp:668-708`. | Per-site spherical tail and competitor-pair certificate, margin-aware training and depth policy. |
| G6 FAIL, MSE .025580 | T1 HIT smoothing/null and undertraining, T2 HIT plane conditioning, T3 residual anchor unlock, T4 conditional variance only | `vhat=z0/hypot(z0,z1)`, random nearest null .018452, hard edge energy 23.64× easy. `codecs.hpp:149-198`, `experiment.hpp:546-564,1051-1053`. | Nearest-observed residual prediction, visual-plane conditioning, matched modality supervision. |

**Law 4 verdict.** Five locked gates remain FALSIFIED. The gate checks and replay integrity passed. G4 passes at the emitted checkpoints, with the parent report's PARTIAL/FRAGILE qualification on full-ledger exactness. This peel establishes exact implementation/algebraic mechanisms and frozen-weight intervention evidence. End-to-end retrained effect sizes remain open; the proposed fixes below have explicit falsifiers.

## 1. Evidence and method

- Frozen seed 23901, 4 threads, 98,688 trainable scalars per arm, 147/147 preflight, 159/159 final checks, direct/replay difference 0/0/0, WEIGHTS=0 new checkpoint payloads in the workspaces, as reported in `REPORT_W21_LPI239_STAGE3B_V11_BENCHMARK_RESULTS.md` lines 3-35 and 2599-2621. Final receipt has 159 passed entries (150 unique names, with the three pack-parity names repeated at four checkpoints).
- Receipt `STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json`, SHA-256 `1f5c91e0bbfa26a86b472307023d107c776610c1dd6acdc61ae6c6e6537dd894`. Original binary SHA-256 `e7b2a95216a83df621904f42d6dfa548ca41024332fa30865d5fd9d8bc149de5`.
- Standalone `diagnose_tidepool_v11_peel.py` independently checks all 17 gate conjunctions, exact GF(16) code overlaps, supervision/clock arithmetic, and hashes of receipt-linked checkpoints, data and replay logs. The NumPy forward reconstruction unpacks the existing native weights in RAM, regenerates the frozen MT19937-64 masks/Box-Muller noise, and implements the encoder, pressure, controller, sphere update, codec and circle decode equations. It reproduces centered spectra (absolute tolerance 5e-4), CE/BPB/MSE (2e-5), replay gaps (1e-4), endpoint distances (1e-5), and all original per-window flip counts (exact integer parity). FP32 storage and FP64 pressure/reductions are modeled. Native FMA/Cholesky accumulation may differ within these tolerances. The reconstructed per-site flip indicators support the threshold sweep, with the logged per-window counts serving as their parity control.
- SOP-25 preserves the original discrepancy and inverts each retained assumption. SOP-27 applies T1 implementation/capacity, T2 metric/representation, T3 dual/inversion, and T4 a tight obstruction under explicitly stated hypotheses. Each section identifies which claim survives. All interventions use frozen weights and identical evaluation examples, with no new training or binary execution. Cross-architecture training effects require future matched runs. The locked gate definitions are in `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md:126-131`.
- The benchmark report explicitly qualifies the FLOP/logical-traffic ledger and hardware counters. Reported compute and traffic matches inherit that uncertainty. Actual elapsed times, held-out scores, and equal-exposure results are directly measured.

## 2. G3 | the minimum is an encoder/controller phenomenon

### Layer 1 | locate the rank and correct the metric (T1, T2)

`experiment.hpp:522-536,574-597` pools the **actual down-projection inputs** for all 512×64 sites of each held-out hole panel. Layer 0/1 are the two encoder controllers (width 128), layers 2..7 are the six shared scans (width 64). `checks.hpp:17-54` centers columns, forms H = (X - mean)^T (X - mean), and computes eigenvalue entropy Hs and PR. Effective rank = 2^Hs. PR = tr(H)^2/tr(H²). The binding G3 limits are **PR ≥ 8 and max absolute channel correlation ≤ .995**, with effective rank an additional diagnostic. Centering eliminates the simple positive activation DC level. A common *varying* scalar survives centering.

| Point / holes | Encoder 0 erank / PR | Encoder 1 erank / PR | Scan 1 erank / PR | Scan 6 erank / PR |
|---|---:|---:|---:|---:|
| init / 16 | 10.4173 / 2.8359 | 16.2282 / 4.2661 | 12.8116 / 4.0585 | 12.4212 / 3.9512 |
| init / 32 | 11.4502 / 2.9969 | 15.6672 / 4.0210 | 12.5381 / 3.8945 | 11.7319 / 3.6712 |
| compute / 32 | 1.9203 / 1.2615 | 3.1270 / 1.7726 | 7.2379 / 3.9118 | 6.9360 / 3.8119 |
| wall / 16 | 1.5312 / 1.1655 | 4.0754 / 2.7397 | 4.5861 / 2.3318 | 4.6551 / 2.3698 |
| wall / 32 | **1.3533 / 1.1001** | 2.3927 / 1.4456 | 4.8321 / 2.4507 | 4.8469 / 2.4984 |

The minimum is already present before the first pressure solve or normalization, in the 128-dimensional first encoder. At wall on 32 holes its largest covariance eigenvalue holds **95.3255%** of centered energy, max correlation .99879947. Encoder 1 correlation .997917; all 16 PR checks at wall fail and four encoder correlation checks fail. At init all 16 PR checks fail. At compute all 16 PR checks fail. The raw activation envelope is healthy (held-out wall 7.76554, compute 7.66176, training max 8.48241 ≤ 9.0001). The training ledger's final-update rank 4.99654 is a different pooled final-scan sample (`optimizer.hpp:136-142`, `experiment.hpp:296-299,395`).

### Layer 2 | exact common-direction source and trained amplification

Let x = s(f), s(t)=t/√(1+t²). The shared controller is implemented at `model.hpp:118-128` for every encoder and scan:

```text
pg = Wg x + 1 (a^T x),  pv = Wv x + 1 (b^T x)
g = .5 + .25 s(pg),      v = 1 + .5 s(pv)
h = g ⊙ v,              down = Wd h
dh/dx = diag(.25 v ⊙ s'(pg)) (Wg + 1 a^T)
      + diag(.5 g ⊙ s'(pv)) (Wv + 1 b^T)
```

The two learned 64-vectors broadcast their dot products into every channel. First-order expansion near zero gives h ≈ .5 1 + .25(Wg+Wv)x + .25 1(a+b)^T x. With independent unit rows, isotropic input and small signal, expected covariance is proportional to I + 11^T. Its normalized leading eigenvalue is (H+1)/(2H), PR = 4H/(H+3), giving 3.9084 at width 128 and 3.8209 at width 64. This explicit ensemble null predicts low PR even at random initialization. Unit row initialization (`model.hpp:31-45`) preserves weight norms and permits many rows to align with the same functional direction.

Frozen diagnostic on the 32-hole panel (same x, weights and masks):

| Checkpoint | erank of x before controller | actual h erank / PR | zero only a,b broadcasts erank / PR |
|---|---:|---:|---:|
| init | 59.1903 | 11.4502 / 2.9969 | 55.1813 / 41.8077 |
| compute | 48.5930 | 1.9203 / 1.2615 | 4.7124 / 2.1953 |
| wall | 48.7851 | 1.3533 / 1.1001 | 2.1971 / 1.3843 |

Holding only broadcast terms gives an exact rank-one field (all channels identical). This intervention demonstrates the architectural source of the initialization failure and its additive influence at wall, while the large remaining compression in the channel-specific projections shows that training has learned aligned directions as well. On the 16-hole panel, removing broadcasts from all controllers lifts wall scan-6 erank from 4.6551 to 7.4669, PR from 2.3698 to 4.8854, but CE worsens from 4.47381 to 4.58594. A post-training deletion fails the target. The proposed change must be trained from init.

**T1 optimization.** `experiment.hpp:96-116` sweeps just the baselines. Their 1x/.95 to 4x/.999 pilot improvements were 7.45968→6.34928 and 7.63322→6.57078 BPB. Tidepool uses a different optimizer: `optimizer.hpp:45-85` computes eta=.025 f(t), beta2=.95, 2×2 inverse fourth-root factors on both sides, tangent projection and row-normalized steps. Passed-in multiplier and beta2 are ignored in that branch. Baselines use AdamW eta=.002 f(t) × multiplier (selected .008 f(t)). Tidepool already has larger nominal angular step size, and per-row step direction is normalized. Multiplying an unused CLI value cannot change training. The init G3 failure proves insufficient LR is unnecessary for the failure. Trained worsening is real, but an LR causal effect requires implementing and sweeping the actual geometric optimizer. The mu ablation changes downstream scan computations and cannot affect encoder 0.

### Layer 3 | test centroid and recurrent projection hypotheses (T2, T3)

The byte objective includes exact CE and a .25 spherical cosine penalty (`model.hpp:444-465`). For unit codewords c_b and conditional law p, m=Σp_b c_b, the unconstrained square-loss optimum is m. Unit-sphere chord MSE or cosine optimum is m/||m||. The actual joint risk is

```text
L(z;p) = log Σ_b exp(16 c_b·z) - 16.25 m·z + .25
∇L = 16 (Σ_b q_b c_b - m) - .25 m
```

with tangent projection for sphere motion. A cosine optimum alone need not minimize this CE. GF(16) code maps (a,c,a xor c,a xor 2c) to four one-hot length-16 blocks scaled by 1/2. Each pair of blocks is bijective over bytes, so uniform E[c] = 1/32 in every component, ||m||=1/4. Uniform centered covariance has 60 eigenvalues 1/64 and four zeros, effective rank **60** (uncentered code rank 61). Uniform conditional means are identical, with zero centered variance across contexts. Constant direction alone has undefined centered effective rank. For p = (1-alpha) Uniform + alpha point mass at b, ||m||² = 1/16 + 15 alpha²/16. If b ranges uniformly across contexts with fixed alpha>0, conditional means have centered rank **60**, effective rank 60; ambiguity by itself need not compress rank. If contexts share a single varying direction, centered rank can be one. Entropy alone cannot identify context covariance.

| alpha | entropy (bits) | mean norm | CE using normalized cosine centroid (bits) | top gap (nats) |
|---:|---:|---:|---:|---:|
| 0 | 8 | .25 | 8 | 0 |
| .1 | 7.64685 | .26810 | 8.39023 | 4.47602 |
| .5 | 4.98155 | .54486 | 9.93085 | 11.01196 |
| .9 | 1.26407 | .90657 | 2.14897 | 11.91299 |
| 1 | 0 | 1 | .0005634 | 12 |

Thus fixed-code CE has its own calibration problem and centroid regression has a precise ambiguity mechanism, but G3's measured minimum is in a hidden controller before the byte readout. Low margin is a distinct held-out phenotype; the table even provides high-margin ambiguous counterexamples. A joint attribution of G2/G3/G5 to posterior averaging is FALSIFIED as a necessary explanation.

For pressure, let U be the matrix of normalized, RoPE-rotated query columns and W=diag(w_i), w_i∈{.5,1}. In `pressure.hpp:70-87`, the weighted singular values of X=U W^(1/2)/8 transform by

```text
P W^(1/2)/8 = (I+lambda X X^T)^(-1) X
s -> s/(1+lambda s²)
complement -> lambda s³/(1+lambda s²)
```

before per-site inverse rotation. Relative amplification of an existing singular-value ratio s1/s2 is (1+lambda s2²)/(1+lambda s1²) ≤1 for s1≥s2; the map may reorder singular values. For s=(.8,.2,.05) the leading pair ratio 4 at lambda=0 becomes .862745 at 8 and .424581 at 32. This is spectral suppression of a dominant rotated mode, with the complement emphasizing larger modes. The scan as a whole is nonlinear, signed, input-dependent, forced by C, z0 and local neighbors, and clamped at observed sites (`model.hpp:199-245`). Its tangent update z' = normalize(z + c beta d/√(1+||d||²)), d = (I-zz^T/||z||²)y, is neither a stationary positive linear map nor a proof of global state contraction. For d=0 every z is fixed, already a counterexample to universal PF convergence. The motion inequality bounds increments of an individual trajectory. It supplies no two-trajectory contraction claim. The shared six scans recover rank relative to the encoder; wall scan-1 to scan-6 erank is flat/slightly rising. A universal power-iteration explanation fails T3.

## 3. G2 | quality, information and calibration

### 3.1 Exact measured decomposition (T1)

| Point | Metric | Tidepool - AR | MDLM - AR | Tidepool - MDLM |
|---|---|---:|---:|---:|
| wall | BPB | 3.040527 | 3.184146 | -.143619 |
| wall | 16-hole CE | 1.567384 | 2.152151 | -.584767 |
| compute | BPB | 3.294558 | 3.004733 | +.289825 |
| compute | 16-hole CE | 2.031051 | 2.120521 | -.089470 |
| bytes | BPB | 3.063907 | 3.066228 | -.002322 |
| bytes | 16-hole CE | 1.970546 | 2.142621 | -.172075 |

The identity (T-A)=(M-A)+(T-M) is exact. It isolates the measured masked baseline contrast. Since MDLM and AR share the baseline model layout, trained with the same selected AdamW settings, this comparison supports a large masked-vs-causal protocol deficit. The contrast includes different objectives, mask patterns, causal context, update counts and budgets, so it cannot identify each causal contribution in bits. In particular the conditional BPB panel sequentially exposes true suffix bytes to all arms (`experiment.hpp:500-520`); the random holes panel gives Tidepool/MDLM all observed context while AR uses greedy causal fill (`experiment.hpp:530-543`). This difference matters in any causal decomposition.

Each wave has seven text canvases with holes 1,8,16,32,48,56,64 = 225 targets, and one image canvas with 16 or 32 hidden pixels. AR has 448 text + 64 image supervised sites each wave, diffusion 225 text + 24 image averaged, 48.6328% overall density. Each example's loss is divided by its target count and examples are then averaged (`model.hpp:444-448`, `optimizer.hpp:149-169`); density measures distinct target opportunities, not a scalar halving of total gradient. One canvas per wave of Tidepool receives partial target-correlated noise at t=.875; MDLM ignores time in its masked lookup.

| Point | Tidepool text targets | AR text targets | MDLM text targets |
|---|---:|---:|---:|
| wall | 4,704,300 | 5,221,888 | 1,904,400 |
| compute | 1,070,550 | 3,955,840 | 1,904,400 |
| bytes | 1,904,400 | 3,791,872 | 1,904,400 |

Wall Tidepool processed 1.79× AR sites but only .9009× AR text targets. At provisional compute match it saw .2706× AR. Wall supervised text/s ≈ 21,385 vs 23,739 vs 8,658. Thus a productivity advantage and a supervision disadvantage coexist. Accuracy wall 16-hole .289917 vs .602661 and .128784 (2.251× MDLM). G2 also fails 32-hole floor (.186707<.20), relative accuracy on both panels, and live invalid UTF-8 (.507813 > .098125). Live suffix sampling freezes Tidepool's prediction once (`experiment.hpp:607-616`) while the baselines recompute after each sampled byte. This is another concrete exposure/feedback difference. The MDLM contrast supplies evidence for the shared difficulty, with exact causal attribution still open.

### 3.2 Why the mean branch is weak

From `pressure.hpp:73-87`, mu_i = R_i^T (Σ_j w_j u_j/64). Orthogonal rotation preserves its norm. Per head ||u_j||<1, so ||mu_i||≤Σw_j/64≤1; for zero-mean independent isotropic u, RMS ≤√Σw_j²/64 (≤.125 per head), while coherent modes can increase it. Its gradient in rotated frame (`pressure.hpp:98-125`) has mean contribution w_i/64 Σ_j R_j bar_mu_j, then inverse RoPE and J_q=(I/(1+||q||²)^(1/2) - qq^T/(1+||q||²)^(3/2)). It adds only into the controller preactivation, unlike 4p and ell, which also enter the direct state update (`model.hpp:212-240,299-301`). Saturation multiplies this branch by s'(pre)=(1+pre²)^(-3/2).

Frozen wall 16-hole replay, masked-site mean vector norms over scans 1→6: mu .660→.697, 4p 3.461→3.063, ell 4.056→4.700, C 6.413 throughout, s'(pre)⊙mu .306→.276. Compute mu .628→.685 and s'⊙mu .313→.311. Central finite difference at gain 1 with step .01 gives dCE/dgain = -.001271 bits at wall, +.001460 at compute. This confirms a weak **functional** gradient for that scalar gain, with branch parameter gradients depending on the full reverse path. Removing mu changes CE +.001484 wall / -.001097 compute / -.003966 bytes. Removing pressure lambda instead costs +.045683 / +.075754 / +.046269 bits; complement costs +.109461 / +.124140 / +.125757 on the first 64 examples. Parent trajectory CIs exclude zero for lambda. Lambda pressure helps quality even though it cannot repair encoder collapse.

### 3.3 T2/T4 | a tight readout limitation plus actual calibration measurement

The exact byte logits are 8Σ four selected coordinates = 16 c_b·z (nats), equivalent on the unit sphere to -8||z-c_b||² up to a common constant (`codecs.hpp:29-49`). Each logit is an additive function of four GF(16) symbols, and softmax depends on only 60 centered degrees of freedom. There are 255 free centered log-odds in an unrestricted byte law. Moreover ||z||=1 bounds every pairwise logit gap by 16√2 ≈ 22.6274 nats. No finite unit-vector logit can exactly produce a delta distribution. These limits concern the fixed readout family.

A concrete T4 witness uses a fifth independent linear form a xor 4c (with field multiplication mod x⁴+x+1). Uniform probability on its zero fiber has 16 bytes, entropy 4 bits, uniform marginals on each of the four stored symbols, and exactly the same centroid as the uniform 256-byte law. For every additive fixed-code logit vector l, E_fiber[l]=mean_uniform[l]. Jensen gives log Σ exp(l)≥log 256+mean(l), hence CE on the fiber≥8 bits. Constant logits attain 8. Unrestricted log-odds can approach 4 bits. Thus a **4-bit unavoidable excess** for this explicit family member, including the cosine-augmented risk whose target moment is identical. The witness is independently enumerated with integer GF arithmetic in the script. It is not a measurement of the empirical corpus's conditional entropy. The actual conditional distributions are unknown; the G2 gap cannot be identified as this bound.

On frozen wall conditional logits, inverse-temperature fitting on the first 64 windows gives scale 1.14835; on the other 64 BPB moves 5.09225→5.09818, a degradation .00593. Same-panel optimistic temperature oracle gives scale 1.10267 and BPB 4.92474 vs 4.94178, a mere .01704-bit gain. Scalar recalibration alone cannot close the measured 3.04053-bit gap. The remaining representation loss, training budget, supervision and context effects are jointly confounded. A proper conditional CE head with a matched parameter/compute null is the test for the readout portion.

## 4. G1 | invert the clock denominator, then the hot path

| Arm | F/B excluding repack ms/update | optimizer | reduction | repack | remaining charged | charged total |
|---|---:|---:|---:|---:|---:|---:|
| Tidepool | 13.14308 | 2.02419 | .11590 | 2.45485 | 3.29293 | 21.03095 |
| AR | 12.55654 | 3.15328 | .09036 | .99649 | 20.90901 | 37.70568 |
| MDLM | 17.82273 | 3.02288 | .11052 | 1.17604 | 29.76958 | 51.90175 |

`experiment.hpp:327-358,410-424` charges elapsed training update including batch creation, gradient, spectral diagnostic and snapshot work. The `forward_backward_ns` denominator explicitly subtracts interval-union repack time; forward/backward includes per-canvas activation diagnostics. Solver intervals may overlap repack/other worker intervals; solve 9.55346 ms/update is a nested timer and cannot be added to the table. Remaining charged time is the measured residual, including pooled spectral work, batching, lane setup and snapshots. Baselines' much larger residual makes total charged sites/s a mixed systems-and-instrumentation metric. Pilot strips without training rank diagnostics had 59.15k/68.04k/66.29k sites/s at 4 threads; full measured 48.66k/27.13k/19.70k. L2 miss and cycles/site hardware counters are unavailable, so cache residency and intrinsic core speed cannot be isolated from these timings.

Tidepool numerator = 4.594945 ms, ratio .349609, actual fraction of whole charged wall .218485. Gate demands <1.971463 ms overhead at fixed F/B: **>57.095% numerator reduction**. The main measured costs are per-dense-backward transposition (`kernels_avx512.hpp:47-49`, repeated for every example/scan) and the serial spherical optimizer with pair-root checks, row passes and allocations (`optimizer.hpp:45-86`). AdamW applies only to AR/MDLM. Eliminating optimizer alone leaves ratio .195597; eliminating packing alone leaves .162830, so neither suffices. Perfect packing elimination plus >8.34% reduction of remaining optimizer+reduction reaches the gate; at fixed F/B, removing all overhead would ceiling at 1.27957× speed and just reaching the gate at 1.14252×. These are Amdahl arithmetic, not measured new speeds. A transpose cache per model update amortizes identical weights across examples and shared scans. Packed layout of 98,304 dense FP32 scalars costs 393,216 B for a second transpose view, potentially affecting L2; tile streaming or reuse against the actual cache budget must be tested. SIMD the existing tangent / covariance / row-retraction equations, hoist invariant allocations, and fuse eight-lane reduction in original accumulation order. Microbatch accumulation reduces optimizer frequency if effective batch changes, but preserves existing schedule only when accumulation groups reproduce the same logical update. G1 is a T1 engineering opportunity, with no T4 physical limit observed.

## 5. G5 | exact safe margin geometry and replay threshold sweep

For any pair b,a, l_a-l_b=16(c_a-c_b)·z. Codes either share one block (distance √(3/2)) or none (√2). Cauchy-Schwarz gives a sharp universal difference Lipschitz constant **16√2**, 22.6274 instead of 32. The original uses two independent 16-Lipschitz bounds, giving a √2 looseness (1.414×), far below 10–30×. For an actual pair the tight constant is 16||c_a-c_b||. An exact spherical crossing radius for gap g>0 at unit z is sqrt(2-2 sqrt(1-(g/L)²)); check every competitor with its own L, using outward rounding and KAPPA_FP. For a site tail, c after scan k equals Q_i Δ_i,k (after the first scan's half factor). `model.hpp:236-251` bounds future motion by repeated Q_i and EPS_FP addition with outward rounding, and then takes the **max across hidden sites** R. Retaining each site's bound and using the exact chord relation Δ_next≤sqrt(2-2/sqrt(1+c² beta²)) (beta≤1) can tighten it with rigorous FP allowance. Current adaptive exit is solely R≤.32 at depth 2..5; certification is post hoc, so uncertified exits are expected.

| Wall population | q10 / median / q90 site gap | q10 / median / q90 32 R κ | Median R / actual max endpoint motion |
|---|---|---|---:|
| easy (1 hole) | .10449 / .55663 / 1.84124 | 1.87472 / 3.28731 / 9.66633 | 6.068 |
| hard (32 holes) | .02980 / .15227 / .41928 | 5.60863 / 5.80238 / 6.14081 | 2.128 |
| compute easy | .08318 / .54590 / 1.69910 | 2.24713 / 4.01383 / 9.78330 | 4.319 |
| compute hard | .12620 / .36597 / .56398 | 4.10698 / 4.51217 / 5.46753 | 3.713 |

Wall hard minimum-gap median is .006064 vs typical threshold 5.80238. The joint condition across 32 holes dominates window coverage. At wall 19 easy and 2,103 hard sites change decoded byte between adaptive and six scans, 2,122/16,896 overall. Compute 37+300=337; bytes 22+1,446=1,468. The original bound is sound on the logged examples, with zero certified flips and coverage 26/1024 wall, 3/1024 compute, 11/1024 bytes. It certifies zero hard windows at every point.

**Exact replay sweep on wall** (recorded gap and R, reconstruct site flip indicators from frozen weights, all original per-window flip counts reproduced). Divide the original threshold by d. Rates use only sites selected at that threshold. Only d=√2 is justified as a universal improvement of the Lipschitz constant with FP allowance; larger divisors are exploratory empirical thresholds.

| d | certified easy windows | certified hard windows | selected hard sites | selected site flips easy / hard | selected site flip rate pooled |
|---:|---:|---:|---:|---:|---:|
| 1 | 26 | 0 | 0 | 0 / 0 | 0 |
| √2 | 41 | 0 | 0 | 0 / 0 | 0 |
| 2 | 81 | 0 | 2 | 0 / 0 | 0 |
| 5 | 206 | 0 | 135 | 0 / 0 | 0 |
| 10 | 315 | 0 | 782 | 0 / 0 | 0 |
| 20 | 403 | 0 | 3385 | 1 / 28 | .766% |
| 30 | 438 | 0 | 6356 | 3 / 121 | 1.825% |

At d=30, wall easy certified scan-2 increases to 67, but unsafe flips already occur and coverage remains below 512. Compute d=30 gives 409 easy +14 hard windows and 4+9 selected site flips. Even substituting actual max endpoint distance in hindsight (oracle, unavailable online), with the rigorous 16√2 constant, certifies only 274 easy and zero hard wall windows. This proves the original coefficient alone is insufficient and much unexplained slack is in the motion radius and weak multi-hole margins. A coupling to G3 is plausible; causal rank-to-margin attribution needs retrained rank intervention. 

Wall early scan-2 count 92<128, hard−easy depth .183594<.5, certified easy scan-2 zero<64, and adaptive CE 4.789997 fails reversed-depth CE−.005 = 4.784642. Compute certified accuracy zero on three windows (threshold .5), and certified count is tiny. All early windows and 1.62037× wall throughput (1.36198× compute) satisfy only part of the locked G5. Reversed-depth control is essential to test whether the difficulty decision actually allocates compute usefully. T4 here is conditional geometry: if gap is at or below L times a justified radius, a generic Euclidean ball includes a competitor hyperplane point (sharp at equality). For the sphere use the angular crossing radius above. It restricts proof from gap and radius alone and admits better trajectory bounds and stronger margins.

## 6. G6 | visual failure is against nearest interpolation

Wall random hidden MSE Tidepool .02558035, AR .02128074, MDLM .02314848. Difference vs AR +.00429961 (20.20%). At wall the learned-control tolerance is +.01, so G6's **only failing clause** is nearest-null improvement: .02558035 > .98×.01845195=.01808291. Compute .03470420 fails both null and learned-control (limit .03164436), bytes .03655501 also fails both. Central wall .10480505 vs nearest .02234273. Clean codec MSE 2.48918e-17, no flags, no observed changes, and text/image/text weight/logit replay passes.

The frozen visual generator has easy smooth subbands (.7–2 cycles), an oriented smooth edge and gradient. Hard adds 4–8 and 3–7 cycle gratings, random geometric occluders and checker texture (`stage_lpi239_data.py:59-81`). Directly measuring frozen held-out 8×8 data, mean adjacent squared difference is .00170966 easy vs .04041870 hard (23.64×), variance .091568 vs .152346. The full-tiles random nearest baseline is .00175745 easy and .04053896 hard, while Tidepool is .01432836 easy and .04157483 hard (2.90157×). Relative to nearest, easy is 8.15× worse and hard 1.026× worse. Therefore most of the avoidable visual defect is on smooth easy tiles, while hard intrinsic spatial variation is much greater. Full-tile numbers pool equally sized strata (65,536 hidden pixels each); the locked 256-patch panel is a different sample.

Circle code uses only the first two of 64 coordinates. Let rho=√(z0²+z1²), f=z0/rho. `codecs.hpp:149-198` gives grad f=(z1²,-z0 z1,0,...)/rho³, norm |z1|/rho² ≤1/rho. The remaining 62 coordinates affect plane radius through learning and motion, even though global sphere normalization cancels out of the ratio. The gradient vanishes at z1=0 (away from origin) and becomes ill-conditioned at small rho. Frozen wall random hidden plane radius q10/med/q90=.20359/.28406/.32325 (min .12334); only ~8% squared plane mass at the median. The exact singularity threshold 2^-20 is far away on these scored examples. A radius conditioning issue is real, with finite gradients here. Visual MSE already uses decoded scalar regression, whose unrestricted Bayes optimum is E[pixel|context] and risk Var(pixel|context); data-specific Bayes risk is unmeasured.

| Frozen wall intervention on identical 256 patches | random MSE | central MSE |
|---|---:|---:|
| normal | .02558035 | .10480505 |
| identity pressure RoPE | .02550623 | .10166937 |
| zero controller broadcast terms | .03140406 | .10833064 |

RoPE inversion is nearly neutral on random holes and helps central holes modestly. Removing shared terms after training actually worsens both panels. This contradicts an attribution of the entire AR gap to 2D RoPE or immediate rank repair. Code's 2D rotation acts in the pressure query/mean heads (`codecs.hpp:208-265`, `pressure.hpp:73-87`) and is undone at each output. It does not rotate the circle decoder directly. The low-rank learned representation and supervision imbalance (only 1/8 canvases visual with 16/32 random holes, no central-mask training) warrant controls. A local, observed-pixel anchor offers a concrete T3 inversion; preserving the nearest interpolation prediction as the explicit residual null protects the smooth case. T4 conditional variance sets the true minimum MSE for a fixed observation distribution; no evidence shows the experiment at that floor.

## 7. G4 | retain the measured success

W4 BPB changes (Tidepool/AR/MDLM): wall +.00759663/+ .05188367/+.00501828; compute +.00188002/+.02754624/+.00501828; bytes -.01345201/+.03207889/+.00501828. The positive BPB degradation is 6.83× and 14.65× smaller than AR at wall/compute. Wall Tidepool KL .00517657 nats versus AR .03688897 and MDLM .00459589. G4 passes its relative MDLM tolerances, but MDLM has smaller absolute wall W4 loss. Unit row geometry and bounded controller activations are compatible with this evidence. A causal attribution of W4 resilience solely to row shells or low rank requires ablation. Any increase in rank or decoder capacity must pass exact 56,832 B packing, expanded parity, the original KL/BPB/accuracy/live gates, and preserve the observed AR loss advantage on new runs.

## 8. v2.0 ranked surgical blueprint and kill gates

These are proposed falsifiable interventions, ranked by expected leverage based on the measured mechanisms. Each row defines a matched null and a kill condition. No numerical retrained gain is presumed. Keep pure C++20/AVX-512, 98,688 trainable scalars, 98,304 dense +384 preserved, G32 W4 payload 56,832 bytes, same frozen splits, seed schedule, panels, replay checks and weight-free workspace. Test single interventions and the winning pairwise combinations before the joint candidate. Record candidate hashes and gate thresholds before a new run. Preserve seed 23901 for comparison, then run seeds 23902–23905 under identical settings to estimate uncertainty.

| Priority | Candidate / exact change | Matched null and decisive kill gates |
|---|---|---|
| 1, rank then quality | **Controller diversity.** Reduce common broadcasts to (a·x)/√H and (b·x)/√H; mix a fixed signed lift S(x) into the down input, e.g. h_new=.625+.25 s(Sx)+.25(h-.625), S=I for H64 and [I; normalized Walsh-Hadamard] for H128. Range [.25,1.00] analytically. All weights remain active, widths fixed. Train jointly from init. | Original controller and broadcast-scaled-only control. Kill if **any** PR<8 or |corr|>.995 at init/wall/compute/bytes, raw ratio>9.0001, centered max/median≥20, or unit-shell/replay failure. Require wall 16/32-hole CE and BPB improvement against original with paired trajectory CI; frozen deletion alone already failed. Preserve G4. |
| 2, BPB | **Supervision and actual optimizer pilot.** Implement eta=.025 f(t)×m and beta2 in both moment factors/bias correction. Sweep m∈{.25,.5,1,2}, beta2∈{.95,.99,.999} with the same per-candidate budget for comparisons; keep baseline grids. Schedule more 1/8/16-hole suffix examples for conditional CE, use deterministic target-opportunity matching and report loss weighting. Compare CE-only (cosine coefficient 0) vs .25 while holding all other factors. | Matched 225-slot mask schedule, effective-target-count control and LR-only controls. Kill if no paired BPB improvement ≥.10 bits at fixed exposure and provisional compute, or rank/shell/G4 regress. Final G2 demands BPB≤better control+.25 and ≤unigram-.10, both hole accuracies≥.20 and ≥better control-.03, UTF-8≤worse+.02, distinct-2≥.90×smaller, zero unresolved. |
| 3, BPB / calibration | **Parameter-neutral readout residual.** Move one existing 128×64 encoder gate matrix (8,192 scalars) to 256×32 packed residual readout W. Share the corresponding remaining 128×64 projection across g/v with fixed signed modulation, keeping all scalar vectors. Use l=16 c_b·z+W_b Pz, P fixed orthogonal 64→32 projection, rows normalized; train CE through both terms. Preserves exact dense scalar and W4 G32 counts (256×32 aligns tiles). Existing RS input/roundtrip stays intact. Re-derive certificate L from changed decoder. | Tied controller with zero residual (same parent shape and changed controller), RS-only, temperature-only, and fifth-fiber constructed test. Kill if held-out BPB fails ≥.10-bit gain vs tied null or G3/G4 gates regress. Pilot alternative if tying worsens rank: reallocate the other encoder gate matrix with matched control. Fixed 60-D obstruction is bypassed only in the effective new joint features; check rank of combined centered logit map, and avoid claiming fully unrestricted softmax at width64. |
| 4, speed / exit | **Cache/SIMD and certifier.** Hoist transpose out of example/scan backward (one per updated matrix; tile if necessary), SIMD pair preconditioning, reuse workspace, fuse lane reductions, keep tangent retraction and exact update schedule. Certify via per-site tail radius and all pair-specific L (or the exact sphere-crossing radius), outward rounding. Use differentiable margin loss max(0, L_i R_i κ - gap_i) at early scans and calibrated depth selection, paired with plain CE. | Bitwise weight/optimizer/stream replay and scalar/native parity for engineering-only change; otherwise re-preregister numeric tolerances before a training change. Kill G1 if ratio≥.15 or throughput fails original floors/charged caps/512-wave schedule, with same instrumentation. Kill G5 if early fraction/coverage/certified accuracy or scan-2 count fails locked G5, any certified flip or bound violation, speed<1.10×, any per-panel accuracy loss>.01/CE increase>.05, or equal-scan reversed allocation improvement<.005. No empirical arbitrary threshold division qualifies. Audit L2 working set and W4. |
| 5, MSE | **Visual residual anchor.** For hidden visual sites initialize a circle code for nearest observed pixel (with the same deterministic Manhattan tie rule as the null), and train a bounded residual delta via the existing sphere state, e.g. vhat=clip(v_near+delta,-1,1), with delta from plane coordinates, supervise squared pixel residual and penalize rho below .5. Use matched random/central training mix; observed pixels remain clamped. | Nearest-only null delta=0, original initial noise, identity-RoPE and plane-penalty-only controls. Kill if random MSE>.98×best null (wall reference .01808291), >clean+.04, >best learned control+.01, any flags/observed change, byte codec failure or modality replay mismatch. Require central stress MSE and easy/hard stratified reporting. G2/G3/G4 safety gates apply. |

The combined v2.0 must pass **all original G1–G6**, including original G5 depth (≥128 easy scan-2, easy mean≤3.6, hard−easy≥.5, savings≥.25, nonempty exits, certified fraction≥.5, ≥64 certified scan-2 easy, certified accuracy≥.5), and every G4 relative and absolute clause. Report strict resource matches and independent ledger audit before promoting a compute-efficiency claim. A parameter-budget or W4 failure kills the variant even if BPB improves.

## 9. Recursive stop record

The finite peel uncovered the shared-controller variance mechanism, fixed-code moment restriction, supervised-target deficit, exact pressure spectral map, sharp pairwise certificate and visual interpolation null. T1/T2/T3 have buildable tests. Conditional T4 restrictions apply to the linear fixed-code family, margin/radius information and conditional MSE, with exact proofs supplied above. They do not cover the v2.0 design space. The present read-only investigation stops at the identified training intervention boundary; new controlled training is needed to determine actual gain and the interactions among rank, calibration and exit margins. This keeps the five measured failures visible and places the next falsifiable layer in the blueprint.
