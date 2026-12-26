# W6-A · Does depth reverse the writes? What separates the OV spectra?

LPI-207 / LPI-209 · [Probe](scripts/probe_w6a_depth_phase_and_spectral_law.py) · [Canonical JSON](w6a_results.json) · [Receipt](RECEIPT_W6A.md) · [W5-A](REPORT_W5A_2X2_CAUSAL_ARRANGEMENT.md) · [W4-A definitions and pretrained measurements](SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md)

**Depth alone failed the sign test.** All 20 depth and scale runs had positive pooled middle cosine and radial cross. Even Muon at depth 12 with 25.75× residual growth had cosine +.190 and cross +.371. Scaling both writes reduced growth to 9.18× and left cosine at +.200. Large growth can coexist with reinforcement.

**The optimizer split survived matching.** At four layers AdamW and Muon both reached .4262 CE with perfect copy accuracy. Their mean per-head extreme ratios were 5.10 and 2.70. Flattening each map’s active singular values reduced these to 1.66 and 1.68. Under a common weight and step schedule, adding only the five-step Muon transform to the momentum direction reduced the ratio in both seeds and raised effective rank from 3.58 to 14.28 on average. This identifies an effect of that transform in this training regime. The data do not establish universal optimizer constants or a unique copy circuit.

## Design and evidence standard

The probe trains 30 CPU models from scratch. A and M denote AdamW and Muon. There are 16 native depth runs, four retrained scaled controls (suffix s), two native SGD with momentum runs (S), and eight additional direction controls (suffix c). Every cell uses seeds 0 and 1. Means give each seed equal weight. Appendix A shows both seeds. Heads, positions and layers share model weights or inputs and provide no extra training replicates.

W5-A’s width-64 causal architecture is retained. Each block has learned pre-RMSNorm gains (ε=10⁻⁶), four 16-D heads, QK RoPE base 10000, causal scaled dot-product attention and a sequential 64→192→64 GELU MLP. There are no biases or dropout. Initial weights are Gaussian with SD .02, with trainable token rows normalized once to radius 8. A final RMSNorm feeds an untied 64-way linear head. Drawing that head after the first four blocks keeps it paired across depths. Hash checks cover the head, embedding, gains, common block prefixes and data order.

Eight slot-tagged two-bit opens are followed by their high bits in reverse order, then low bits in forward order. The first token is context. All 23 next-token targets receive equal weight. A permutation of 65,536 words (seed 51234) reserves 512, including W5-A’s first 256 for validation. Seeds 701+s shuffle the rest. Each run uses 200 updates of 16 distinct examples per batch without replacement, or 73,600 targets. The shorter schedule fits the CPU budget. Reference CE and accuracy under uniform independent words are 7 ln(4)/23 ≈ .4219 nats and (16+7/4)/23 ≈ .7717. Seven unpredictable opens account for the ceiling in expectation.

All runs use AdamW for embeddings, gains and readout with peak .007, β=(.9,.95), ε=10⁻⁸, decoupled decay .01. The step multiplier is f=min(1,t/15,.1+(200−t)/70), t=1…200. Body updates cover Q,K,V,O,up,down. A uses AdamW with peak .003. M uses W5-A's five-step polynomial with peak .022 times √max(1,rows/cols), decay multiplier 1−.01×.022f. S uses peak .75 times the raw Nesterov direction with A’s decay multiplier 1−.01×.003f. This controls shrinkage despite the different learning rates. S and M share v←.95v+g, d=g+.95v. S has neither a diagonal preconditioner nor orthogonalization on body matrices. The descriptive native contrast includes differing step sizes.

For M, transpose tall d, divide by its Frobenius norm plus 10⁻⁷, apply X←3.4445X+(−4.775P+2.0315P²)X with P=XXᵀ five times, and undo the transpose. This approximates a polar update. It imposes no exact orthogonality constraint on learned weights.

Development included a seed-9 SGD rate pilot on 128 reserved words at 225 steps. Larger rates sometimes destabilized training. A 220-step timing pilot also exposed outcomes on the study seeds. The final 200-step schedule and smaller early panels give runtime margin. This is an exploratory replication with reused validation data. There is no independent confirmation set.

## Q1 · SOP-25 × SOP-27 depth sieve

### T1 · Check learning, measurement and depth coverage

Each row uses the last checkpoint on 256 sequences (5,888 targets). Accuracy is a fraction. Growth is mean token ‖h_{L−1}‖ divided by mean token ‖h₀‖, from embedding to **input** of the last block. For ℓ starting at zero, discard floor(L/4) blocks on each edge. This retains both blocks for L=2 and blocks 1,2 for L=4. Pool tokens inside each retained block and average block statistics. C- columns use the eight copy predictions at query indices 15…22. N- columns combine the seven opens and eight closes. Each slice has its own denominator.

| Run | CE | Acc | Close | Copy | Growth | Cos | Corr | Cross | C-cos | C-corr | C-cross | N-cos | N-corr | N-cross |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A2 | 0.4264 | 0.7726 | 1.0000 | 1.0000 | 1.5816 | 0.2430 | 0.0967 | 0.3206 | 0.1648 | 0.0952 | 0.1192 | 0.2847 | -0.0139 | 0.3447 |
| M2 | 0.4259 | 0.7702 | 1.0000 | 1.0000 | 3.9785 | 0.2082 | 0.3843 | 0.4045 | 0.0663 | -0.1129 | 0.2644 | 0.2839 | 0.3727 | 0.4245 |
| A4 | 0.4262 | 0.7721 | 1.0000 | 1.0000 | 2.8080 | 0.2253 | 0.1211 | 0.3543 | 0.1798 | -0.0015 | 0.1777 | 0.2496 | 0.0114 | 0.3764 |
| M4 | 0.4262 | 0.7722 | 1.0000 | 1.0000 | 8.6929 | 0.1568 | 0.2826 | 0.3432 | 0.0683 | 0.0595 | 0.2252 | 0.2040 | 0.2498 | 0.3640 |
| A8 | 0.4258 | 0.7731 | 1.0000 | 1.0000 | 4.2036 | 0.2253 | 0.1807 | 0.4127 | 0.1526 | -0.1906 | 0.2672 | 0.2641 | 0.1060 | 0.4368 |
| M8 | 0.4262 | 0.7721 | 1.0000 | 0.9998 | 16.7619 | 0.1897 | 0.2660 | 0.3923 | 0.1218 | 0.0611 | 0.2523 | 0.2258 | 0.2783 | 0.4435 |
| A12 | 0.4339 | 0.7701 | 1.0000 | 0.9944 | 5.2233 | 0.2084 | 0.2106 | 0.4113 | 0.1696 | -0.0450 | 0.2897 | 0.2291 | 0.1814 | 0.4298 |
| M12 | 0.4264 | 0.7728 | 1.0000 | 1.0000 | 25.7488 | 0.1901 | 0.2143 | 0.3709 | 0.1238 | 0.0126 | 0.2482 | 0.2255 | 0.2291 | 0.4148 |
| A12s | 0.4257 | 0.7734 | 1.0000 | 1.0000 | 3.0272 | 0.1813 | 0.1430 | 0.4571 | 0.1552 | -0.1205 | 0.4325 | 0.1953 | 0.0805 | 0.4614 |
| M12s | 0.4262 | 0.7722 | 0.9998 | 1.0000 | 9.1795 | 0.1996 | 0.3239 | 0.4103 | 0.1109 | 0.1921 | 0.3159 | 0.2469 | 0.2979 | 0.4355 |

Both seed-level middle cosines and crosses stayed positive in every cell. Across 152 individual block observations the smallest pooled cosine was +.0987 and the smallest pooled cross +.1033. The worst native A12 seed scored .4424 CE and .9888 copy accuracy. Its better-fitting partner scored .4253 and 1.0000 with cosine +.1812. Underlearning that one seed cannot explain the absence of a sign flip. The script checks validation separation, causal masking, exact residual reconstruction and final readout agreement.

### T2 · Distinguish scale, token selection and the two signs

For each block let A and B be the actual scaled attention and MLP writes, u=h/‖h‖, p=u·A and q=u·B. Both projections use the incoming ray even though B sees h+A. Cos is mean token cosine, Corr is Pearson(p,q), Cross is C=2E[pq]/D with D=E[p²+q²]. In the next table Rad-cos is mean pq/(‖A‖‖B‖), Tan-cos the remaining perpendicular contribution. Drift is 2E[p]E[q]/D and Cov is 2 Cov(p,q)/D.

| Arm | Mode | CE | Copy | Growth | Cos | Rad-cos | Tan-cos | Corr | Cross | Drift | Cov | C-cross | N-cross |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | native | 0.4339 | 0.9944 | 5.2233 | 0.2084 | 0.1432 | 0.0652 | 0.2106 | 0.4113 | 0.3501 | 0.0611 | 0.2897 | 0.4298 |
| A | replay | 0.4703 | 0.9619 | 1.8718 | 0.1676 | 0.0897 | 0.0779 | 0.2701 | 0.4224 | 0.3355 | 0.0870 | 0.2750 | 0.4428 |
| A | retrained | 0.4257 | 1.0000 | 3.0272 | 0.1813 | 0.1395 | 0.0419 | 0.1430 | 0.4571 | 0.4101 | 0.0470 | 0.4325 | 0.4614 |
| M | native | 0.4264 | 1.0000 | 25.7488 | 0.1901 | 0.0967 | 0.0935 | 0.2143 | 0.3709 | 0.3429 | 0.0280 | 0.2482 | 0.4148 |
| M | replay | 0.4718 | 0.9634 | 8.4295 | 0.2086 | 0.1169 | 0.0916 | 0.1922 | 0.3980 | 0.3768 | 0.0212 | 0.2782 | 0.4452 |
| M | retrained | 0.4262 | 1.0000 | 9.1795 | 0.1996 | 0.1018 | 0.0978 | 0.3239 | 0.4103 | 0.3597 | 0.0506 | 0.3159 | 0.4355 |

The scaled intervention multiplies **both** branch outputs by 1/√12 before their respective additions. Retraining changes native growth by −2.20× in A and −16.57× in M in absolute ratio units. The cosine changes are −.0271 and +.0095. These means hide paired variation. Scaled minus native cosine is +.0185 and −.0726 for A, −.0003 and +.0192 for M. There is no consistent directional response. The measured native L=12 radii continue growing into the last block in all four runs. A distinct regime with a true radius plateau remains untested.

Copy conditioning reveals local opposition. Of 152 copy-only layer observations, 2 have negative cosine, 9 negative cross and 76 negative correlation. None of the non-copy layers have negative cosine or cross. In 10 of 20 runs the middle copy correlation is negative even though **all** middle copy crosses are positive. At A8 the average copy correlation is −.191 with cross +.267. Global centering and target conditioning answer different questions. Slot, phase and prefix length still co-vary.

### T3 · Invert the intervention and inspect time

Replay scales the trained native model at inference with weights frozen and recomputes every downstream state. Growth falls further, while pooled cosine and cross stay positive. Replay costs about four percentage points of copy accuracy. Training at that scale largely recovers it. This separates the immediate effect of scaling from adaptation during learning. It does not isolate radius alone because scaling also changes the MLP input and later directions.

Entries give steps 0 / 40 / 100 / 200. L=4 always uses 256 validation sequences. Other depths use the same first 64 for early snapshots and all 256 at the end. Spectra depend only on parameters. The small early differences in activations include sampling variation.

| Run | CE | Cos | Cross | Growth | R/I |
| --- | ---: | ---: | ---: | ---: | ---: |
| A2 | 4.187 / 0.895 / 0.474 / 0.426 | 0.004 / 0.216 / 0.233 / 0.243 | -0.033 / 0.235 / 0.342 / 0.321 | 1.000 / 1.318 / 1.533 / 1.582 | 1.282 / 3.580 / 8.246 / 8.687 |
| M2 | 4.187 / 0.887 / 0.440 / 0.426 | 0.004 / 0.454 / 0.167 / 0.208 | -0.033 / 0.571 / 0.313 / 0.405 | 1.000 / 1.135 / 2.363 / 3.979 | 1.282 / 3.237 / 2.841 / 2.362 |
| A4 | 4.184 / 0.894 / 0.486 / 0.426 | 0.006 / 0.185 / 0.209 / 0.225 | -0.030 / 0.269 / 0.400 / 0.354 | 1.000 / 2.025 / 2.545 / 2.808 | 1.312 / 2.190 / 4.902 / 5.097 |
| M4 | 4.184 / 0.876 / 0.435 / 0.426 | 0.006 / 0.314 / 0.165 / 0.157 | -0.030 / 0.373 / 0.423 / 0.343 | 1.000 / 1.875 / 5.604 / 8.693 | 1.312 / 2.861 / 2.844 / 2.696 |
| A8 | 4.187 / 0.884 / 0.485 / 0.426 | -0.003 / 0.173 / 0.185 / 0.225 | -0.001 / 0.378 / 0.378 / 0.413 | 1.001 / 2.881 / 3.625 / 4.204 | 1.369 / 2.033 / 2.490 / 2.656 |
| M8 | 4.187 / 0.831 / 0.436 / 0.426 | -0.003 / 0.228 / 0.179 / 0.190 | -0.001 / 0.386 / 0.426 / 0.392 | 1.001 / 3.091 / 11.633 / 16.762 | 1.369 / 2.458 / 2.566 / 2.224 |
| A12 | 4.188 / 0.880 / 0.494 / 0.434 | 0.002 / 0.173 / 0.181 / 0.208 | 0.012 / 0.384 / 0.363 / 0.411 | 1.003 / 3.480 / 4.382 / 5.223 | 1.283 / 1.837 / 2.908 / 4.410 |
| M12 | 4.188 / 0.802 / 0.435 / 0.426 | 0.002 / 0.213 / 0.177 / 0.190 | 0.012 / 0.402 / 0.371 / 0.371 | 1.003 / 4.219 / 17.344 / 25.749 | 1.283 / 2.391 / 2.246 / 2.226 |
| A12s | 4.187 / 0.891 / 0.490 / 0.426 | 0.003 / 0.174 / 0.181 / 0.181 | 0.013 / 0.323 / 0.479 / 0.457 | 1.000 / 2.341 / 2.678 / 3.027 | 1.283 / 2.736 / 2.279 / 4.787 |
| M12s | 4.187 / 0.883 / 0.436 / 0.426 | 0.003 / 0.346 / 0.220 / 0.200 | 0.013 / 0.426 / 0.523 / 0.410 | 1.000 / 2.094 / 6.353 / 9.179 | 1.283 / 3.189 / 3.019 / 2.766 |

The pretrained comparison in W4-A used 24 Qwen calls, **32** SmolLM2 calls and 12 Hone calls (six physical blocks reused twice). Its selected middle calls and last-token prompt sampling differ from this sweep. Its pooled cosine/cross values were −.1536/−.0835, −.1276/−.1011 and −.0651/+.2349. The 30-layer description of SmolLM2 in the question differs from the local source. Here near-zero initial cosines become positive by step 40 in every cell mean. At 12 layers positive drift accounts for most of the pooled cross and both radial and tangent contributions to cosine are positive. Training horizon, entropy, shared blocks, input statistics, normalization and decay remain plausible moderators. A discriminating follow-up would hold depth, initialization and target positions fixed, cross longer training with randomized payload entropy and measure drift and tangent alignment at matched loss. Vary decay separately and test a forced radius plateau with identical incoming directions.

### T4 · Certified identities and boundary

Expanding the square gives E[(p+q)²]/D=1+C and C=Drift+Cov, checked to 10⁻¹². At fixed writes, multiplying both by a common positive scalar preserves cosine, correlation and cross. Actual rescaling changes states, so this invariance alone cannot predict the replay. For orthonormal u,v and writes u+2v and u−2v the cosine is −3/5 while C=1. Choosing identical nonzero radial writes makes both positive at any depth. At a single site pre-norm residual blocks can realize the latter by mapping the shared ray onto itself at every block. Thus growth or depth alone imposes no sign. **FALSE_BEDROCK_SUSPECT** applies to a universal depth threshold and to any attribution of the pretrained difference. The proposed transition through 12 fails this finite test.

## Q2 · SOP-25 × SOP-27 spectral sieve

### T1 · Match task, then control weight and update norms during training

As in W5-A, B=OₕVₕ is a single head’s 64×64 map, without attention weights or RMS gains. The full sum over heads would mix different token routes. R and I are maxima of absolute real and imaginary eigenvalue components on the active 16-D restriction. R/I always means the mean of per-head ratios, never the ratio of means. All mid-stack L=4 spectral statistics use eight heads per seed. ‖O‖ and ‖V‖ are mean whole-projection Frobenius norms over the two middle layers. Δ is mean actual Frobenius step over both O and V, middle layers and all updates.

| Arm | ‖O‖ | ‖V‖ | Δ | CE | Copy | R/I | r_eff | σ₁/med | CE₀/₁ | R/I₀/₁ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 3.4296 | 3.4476 | 0.043373 | 0.4262 | 1.0000 | 5.0967 | 7.5169 | 17.3181 | 0.4260 / 0.4265 | 4.9047 / 5.2886 |
| M | 10.3622 | 10.6022 | 0.128108 | 0.4262 | 1.0000 | 2.6963 | 14.5443 | 2.1842 | 0.4254 / 0.4269 | 2.5764 / 2.8162 |
| S | 2.8806 | 2.7832 | 0.028382 | 0.4361 | 0.9893 | 3.2383 | 8.3546 | 14.6905 | 0.4268 / 0.4455 | 3.7470 / 2.7295 |
| Ac | 3.8400 | 3.8400 | 0.144478 | 0.4272 | 1.0000 | 20.7662 | 4.0593 | 133.4652 | 0.4266 / 0.4278 | 12.4662 / 29.0661 |
| Mc | 3.8400 | 3.8400 | 0.144478 | 0.4262 | 1.0000 | 2.2646 | 14.2761 | 2.5257 | 0.4248 / 0.4276 | 2.4120 / 2.1172 |
| Sc | 3.8400 | 3.8400 | 0.144478 | 0.4288 | 1.0000 | 61.7356 | 3.5763 | 293.6011 | 0.4266 / 0.4311 | 28.7410 / 94.7301 |
| Ec | 3.8400 | 3.8400 | 0.144478 | 0.4453 | 0.9780 | 47.7815 | 3.2356 | 251.0770 | 0.4322 / 0.4584 | 33.0141 / 62.5488 |

Native A and M reach essentially identical CE, with very different weight and step norms. Native S is nearer M by mean R/I, but its effective rank and singular concentration are much closer to A. Its seed-1 CE of .4455 misses the .01 nat matching tolerance versus both A and M. Choosing between diagonal scaling and polar updates by nearest R/I alone would be unreliable.

**Matched direction experiment.** Apply the same schedule to every body matrix with no body decay. Let u=W/‖W‖_F. Project update direction d into the tangent plane, normalize the projected direction to z, then set W′=rₜ(cos(.055f)u−sin(.055f)z). Each matrix’s rₜ interpolates linearly from its paired initial Frobenius norm to .06√(rows×cols) by step 100 and stays there. The common angular step fixes squared displacement to rₜ²+rₜ₋₁²−2rₜrₜ₋₁cos(.055f) in exact arithmetic. These are direction controls using a new radial schedule. They do not reproduce the native optimizers’ trajectories.

- **Ac** uses the bias-corrected Adam direction, β=(.9,.95), ε=10⁻⁸. **Ec** removes only the coordinate denominator and keeps the bias-corrected first moment.
- **Sc** uses S’s Nesterov direction. **Mc** adds only M’s five-step transform before the common projection. Matrix-wide scaling factors cancel in the tangent normalization.
- Final O and V norms are 3.84. The largest paired per-step O/V norm spread over all four controlled arms is 3.43e-07. Ac versus Mc CE gaps are .001801 and .000215. Sc versus Mc gaps are .001734 and .003466. All pass .01 and every one of these six models copies perfectly. Ac versus Ec gaps are .005575 and .030556. **Ec seed 1 fails matching**, so the diagonal-only effect at equal loss is unresolved.

**Historical check.** [W5-A JSON](w5a_results.json) at 320 steps gives shell A/M ratios 7.058/1.993 across three seeds. Restricting it to seeds 0 and 1 gives 5.814/2.076. W6-A uses the same validation word hash, with fewer updates and an earlier decay schedule, and gives 5.097/2.696. Seed selection and training budget matter for the comparison. The 7× and 1.9× figures are not constants reproduced at 200 steps.

### T2 · Change the statistic and compare to a random null

For descending active singular values σ, pᵢ=σᵢ/Σσ, r_eff=exp(−Σpᵢ ln pᵢ), E₁=σ₁²/Σσᵢ². The top/median ratio uses the average of the eighth and ninth singular values. Including the 48 forced zeros would make the median meaningless. Thin QR on Oₕ and Vₕᵀ reduces the SVD to 16×16. Reconstruction and restricted eigenvalue magnitudes are checked per head. All decompositions and write statistics use FP64 on FP32 learned weights.

Head50 is the within-seed median of head R/I, averaged over seeds. Med/Med uses median absolute real component divided by median absolute imaginary component within a head, then the mean of defined heads per seed and the mean of seeds. U counts undefined denominators among 16 heads. Real eigenvalues contribute zero imaginary part. No epsilon is added. Every extreme ratio is defined. All rows use the same validation data, including the repeated common initialization.

| Arm | Step | CE | Acc | Copy | ‖O‖ | ‖V‖ | R | I | R/I | Head50 | Med/Med | U | r_eff | σ₁/med | E₁ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 0 | 4.1840 | 0.0114 | 0.0159 | 1.2858 | 1.2694 | 0.013 | 0.010 | 1.312 | 1.267 | 1.545 | 0 | 14.874 | 1.808 | 0.162 |
| A | 40 | 0.8942 | 0.4641 | 0.5095 | 2.5150 | 2.5423 | 0.134 | 0.072 | 2.190 | 1.890 | 5.040 | 0 | 10.103 | 7.769 | 0.481 |
| A | 100 | 0.4864 | 0.7497 | 0.9387 | 3.2821 | 3.3407 | 0.265 | 0.107 | 4.902 | 2.138 | 4.064 | 2 | 7.762 | 16.065 | 0.658 |
| A | 200 | 0.4262 | 0.7721 | 1.0000 | 3.4296 | 3.4476 | 0.304 | 0.094 | 5.097 | 3.248 | 4.915 | 1 | 7.517 | 17.318 | 0.670 |
| M | 0 | 4.1840 | 0.0114 | 0.0159 | 1.2858 | 1.2694 | 0.013 | 0.010 | 1.312 | 1.267 | 1.545 | 0 | 14.874 | 1.808 | 0.162 |
| M | 40 | 0.8764 | 0.4924 | 0.5181 | 4.3344 | 4.3975 | 0.263 | 0.099 | 2.861 | 2.705 | 3.590 | 0 | 15.314 | 1.499 | 0.128 |
| M | 100 | 0.4351 | 0.7702 | 1.0000 | 8.6292 | 8.8082 | 1.142 | 0.413 | 2.844 | 2.935 | 4.124 | 0 | 14.766 | 1.932 | 0.181 |
| M | 200 | 0.4262 | 0.7722 | 1.0000 | 10.3622 | 10.6022 | 1.593 | 0.616 | 2.696 | 2.370 | 2.552 | 0 | 14.544 | 2.184 | 0.210 |
| S | 0 | 4.1840 | 0.0114 | 0.0159 | 1.2858 | 1.2694 | 0.013 | 0.010 | 1.312 | 1.267 | 1.545 | 0 | 14.874 | 1.808 | 0.162 |
| S | 40 | 0.9046 | 0.4535 | 0.4971 | 2.0302 | 1.9676 | 0.091 | 0.029 | 4.413 | 3.705 | 3.648 | 0 | 10.580 | 7.615 | 0.595 |
| S | 100 | 0.7551 | 0.5961 | 0.6128 | 2.7768 | 2.6496 | 0.178 | 0.130 | 1.681 | 1.361 | 4.424 | 2 | 8.538 | 12.846 | 0.626 |
| S | 200 | 0.4361 | 0.7677 | 0.9893 | 2.8806 | 2.7832 | 0.155 | 0.086 | 3.238 | 1.470 | 5.804 | 0 | 8.355 | 14.690 | 0.661 |
| Ac | 0 | 4.1840 | 0.0114 | 0.0159 | 1.2858 | 1.2694 | 0.013 | 0.010 | 1.312 | 1.267 | 1.545 | 0 | 14.874 | 1.808 | 0.162 |
| Ac | 40 | 0.8852 | 0.5043 | 0.5522 | 2.3075 | 2.2976 | 0.115 | 0.074 | 2.090 | 1.742 | 21.513 | 2 | 8.826 | 10.312 | 0.490 |
| Ac | 100 | 0.5134 | 0.7296 | 0.8901 | 3.8400 | 3.8400 | 0.383 | 0.121 | 8.710 | 6.096 | 9.495 | 1 | 4.258 | 75.920 | 0.751 |
| Ac | 200 | 0.4272 | 0.7725 | 1.0000 | 3.8400 | 3.8400 | 0.540 | 0.058 | 20.766 | 14.838 | 6.435 | 2 | 4.059 | 133.465 | 0.781 |
| Mc | 0 | 4.1840 | 0.0114 | 0.0159 | 1.2858 | 1.2694 | 0.013 | 0.010 | 1.312 | 1.267 | 1.545 | 0 | 14.874 | 1.808 | 0.162 |
| Mc | 40 | 0.8994 | 0.4646 | 0.5330 | 2.3075 | 2.2976 | 0.067 | 0.031 | 2.357 | 2.539 | 2.955 | 0 | 15.489 | 1.418 | 0.121 |
| Mc | 100 | 0.4349 | 0.7676 | 1.0000 | 3.8400 | 3.8400 | 0.160 | 0.094 | 1.759 | 1.644 | 1.863 | 0 | 15.089 | 1.803 | 0.168 |
| Mc | 200 | 0.4262 | 0.7722 | 1.0000 | 3.8400 | 3.8400 | 0.190 | 0.089 | 2.265 | 2.427 | 1.782 | 0 | 14.276 | 2.526 | 0.254 |
| Sc | 0 | 4.1840 | 0.0114 | 0.0159 | 1.2858 | 1.2694 | 0.013 | 0.010 | 1.312 | 1.267 | 1.545 | 0 | 14.874 | 1.808 | 0.162 |
| Sc | 40 | 0.8559 | 0.5143 | 0.5791 | 2.3075 | 2.2976 | 0.149 | 0.072 | 3.330 | 2.496 | 13.853 | 2 | 7.276 | 18.496 | 0.656 |
| Sc | 100 | 0.5505 | 0.7243 | 0.8740 | 3.8400 | 3.8400 | 0.322 | 0.085 | 7.947 | 3.285 | 10.580 | 2 | 4.312 | 93.904 | 0.815 |
| Sc | 200 | 0.4288 | 0.7735 | 1.0000 | 3.8400 | 3.8400 | 0.431 | 0.071 | 61.736 | 6.615 | 12.218 | 2 | 3.576 | 293.601 | 0.810 |
| Ec | 0 | 4.1840 | 0.0114 | 0.0159 | 1.2858 | 1.2694 | 0.013 | 0.010 | 1.312 | 1.267 | 1.545 | 0 | 14.874 | 1.808 | 0.162 |
| Ec | 40 | 0.8610 | 0.5262 | 0.5779 | 2.3075 | 2.2976 | 0.116 | 0.071 | 2.449 | 1.802 | 8.345 | 1 | 7.899 | 14.914 | 0.630 |
| Ec | 100 | 0.5676 | 0.7015 | 0.8115 | 3.8400 | 3.8400 | 0.592 | 0.066 | 23.802 | 16.808 | 4.939 | 2 | 4.351 | 82.124 | 0.838 |
| Ec | 200 | 0.4453 | 0.7640 | 0.9780 | 3.8400 | 3.8400 | 0.682 | 0.083 | 47.781 | 8.913 | 9.773 | 1 | 3.236 | 251.077 | 0.866 |

**Ginibre reference.** For 1,024 independent real 16×16 matrices with iid N(0,1/16) entries (variance 1/16, seed 6209), mean R/I is 1.217 (5th–95th percentiles .820–1.736), mean Med/Med 1.308 (.734–2.212, zero undefined), mean r_eff 12.718 (12.199–13.214), mean top/median 2.327 (1.990–2.720). These ranges describe individual draws. This null matches the eigenvalue restriction dimension. Its singular spectrum is a square-map benchmark, whereas the actual OV map has 64-D input and output. Step zero provides the factorization-matched null. Neither null establishes a universal 1.9× reference.

A has already concentrated by step 40 while its R/I still trails M. By step 100 the ranking reverses. At step 200 **M has the larger absolute R** (1.593 versus .304) and larger I (.616 versus .094). A’s ratio is more extreme despite smaller absolute eigenvalue components. Its gap with M persists in the bulk statistic among defined heads, with one undefined A median. At L=8 the native extreme ratios narrow to 2.656 and 2.224. A single rank number cannot predict the trajectory.

### T3 · Remove the proposed cause, exchange spectra and test function

The matched Sc→Mc comparison is the cleanest training intervention. Both seeds move toward a flatter spectrum and lower R/I when the polynomial is introduced. Sc has a head as high as 619.90, so its mean 61.74 exaggerates the typical size. The mean within-seed head median still falls from 6.62 to 2.43. A diagonal preconditioner is unnecessary for extreme ratios. Even Ec is highly concentrated, though its loss confound precludes a clean two-seed estimate. The native three-way ranking and the controlled effect are compatible because the radial schedules differ.

Write the compact SVD as B=UΣVᵀ and set K=VᵀU. Flat replaces Σ by identity. Drop₁ sets the top singular value to zero, retaining the rest. Real-lead is the fraction of heads whose largest absolute real component comes from an exactly real eigenvalue. Alignment is mean |K₁₁|. These are matrix diagnostics. Paired is the fraction with correct original and flipped copy predictions when toggling the matching source bit at i=row mod 8 across 256 validation examples. Intervening tokens stay fixed.

For the functional test, subtract the projection onto each head’s top or bottom left singular vector from its O slice in **both middle layers simultaneously**, then run the entire modified model. This removes the corresponding rank-one term in each OV map. Copy−top and Copy−bottom are resulting accuracies, and the final columns give overall CE after each edit. The bottom deletion is a weak perturbation of different energy.

| Arm | Real-lead | Alignment | R/I | Flat | Drop₁ | Copy | Paired | Copy−top | Copy−bottom | CE−top | CE−bottom |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 0.8750 | 0.1957 | 5.0967 | 1.6618 | 3.7279 | 1.0000 | 1.0000 | 0.8296 | 1.0000 | 0.7396 | 0.4262 |
| M | 0.7500 | 0.3228 | 2.6963 | 1.6827 | 2.4739 | 1.0000 | 1.0000 | 0.9797 | 1.0000 | 0.4934 | 0.4262 |
| S | 0.7500 | 0.1365 | 3.2383 | 1.6331 | 3.6569 | 0.9893 | 0.9727 | 0.9729 | 0.9893 | 0.5237 | 0.4361 |
| Ac | 0.8125 | 0.2349 | 20.7662 | 1.3609 | 5.9584 | 1.0000 | 1.0000 | 0.7725 | 1.0000 | 0.8142 | 0.4272 |
| Mc | 0.6250 | 0.2826 | 2.2646 | 1.4837 | 2.1215 | 1.0000 | 1.0000 | 0.9917 | 1.0000 | 0.5037 | 0.4262 |
| Sc | 0.8750 | 0.1991 | 61.7356 | 1.2696 | 25.9021 | 1.0000 | 1.0000 | 0.8008 | 1.0000 | 0.9411 | 0.4288 |
| Ec | 0.8750 | 0.2400 | 47.7815 | 1.3820 | 10.3118 | 0.9780 | 0.9512 | 0.8784 | 0.9780 | 0.8228 | 0.4453 |

Both A and M pass the paired retrieval test. Removing the top terms costs A 17.04 percentage points of copy accuracy and M 2.03 points. Bottom deletion leaves both at 100%. This supports functional reliance on leading terms in aggregate. The edit changes eight heads, has unequal energy across conditions, and removes singular modes, which need not be eigenvectors. A’s leading real component is positive in only 7/16 heads and M’s in 1/16. Perfect retrieval does not identify one shared internal algorithm or a positive real copying eigenmode.

**Exchange intervention.** Pair heads by seed, layer and slot. Keep ordered singular vectors of one model and insert ordered singular values of the other. These synthetic operators test the algebra of R/I. There is no claim of functional head alignment or behavioral transfer.

| X | Y | Seed | X | X-vectors/Y-values | Y-vectors/X-values | Y |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | M | 0 | 4.905 | 1.987 | 17.894 | 2.576 |
| Ac | Mc | 0 | 12.466 | 1.505 | 58.773 | 2.412 |
| Sc | Mc | 0 | 28.741 | 1.402 | 127.051 | 2.412 |
| Ac | Ec | 0 | 12.466 | 7.522 | 16.784 | 33.014 |
| A | M | 1 | 5.289 | 2.070 | 12.613 | 2.816 |
| Ac | Mc | 1 | 29.066 | 2.286 | 32.515 | 2.117 |
| Sc | Mc | 1 | 94.730 | 1.929 | 67.226 | 2.117 |
| Ac | Ec | 1 | 29.066 | 130.417 | 9.867 | 62.549 |

A vectors with M values yield 1.99 and 2.07. M vectors with A values yield 17.89 and 12.61, overshooting A in both seeds. Flattening largely closes the native gap, while deleting only the first mode leaves part of it. Concentration can drive large ratios with several orientations. The size depends on their interaction. Diagonal scaling alone cannot explain the split, and Newton–Schulz acts on gradients, so its effect on trained singular values is a measured training outcome.

### T4 · Exact algebra and the limit of identification

For rectangular factors the determinant identity det(I+XY)=det(I+YX) follows by eliminating either diagonal block of a block matrix with identity diagonal and off-diagonal X and −Y. Hence det(λI₆₄−OₕVₕ)=λ⁴⁸det(λI₁₆−VₕOₕ)=λ⁴⁸det(λI₁₆−ΣK), first for λ≠0 and then polynomially. This identifies the exact inputs to the ratio. Positive scalar weight rescaling multiplies both maxima equally. Matching final scalar norms post hoc would therefore have been vacuous.

If a rank-one term dominates, dividing B by σ₁ gives u₁v₁ᵀ plus a remainder of norm σ₂/σ₁. For fixed vectors with v₁ᵀu₁≠0 and σ₂/σ₁→0, eigenvalue continuity gives a separated real eigenvalue tending to v₁ᵀu₁ and all others tending to zero. The simple isolated eigenvalue stays real by conjugate pairing. R/I diverges along sequences with I>0. Orthogonal leading vectors void that argument. Conversely, a planar rotation by θ has singular values (1,1) yet R/I=|cot θ| for 0<θ<π/2. Repeating it eight times and embedding in 64 dimensions gives the active head dimensions. The ratio can be arbitrarily large at maximal effective rank.

**Certified** are the restriction, scaling invariance, conditional rank-one limit and failure of rank-only identification. **FALSE_BEDROCK_SUSPECT** covers any optimizer-specific constant, sole-cause claim for native A versus M, and transfer to pretrained copying circuits. The two-seed controlled experiment identifies the polynomial’s effect under the specified update schedule. It supplies no theorem about why every training run should converge to those orientations.

## Architectural implications

Use branch scaling to manage the size of residual growth, with training at the intended scale. A sign reversal is a poor acceptance test here. Log target-conditioned cosine, drift and centered radial terms separately. For OV compression, measure active spectra and validation damage after an edit. A high R/I can accompany a vulnerable leading subspace, and a small ratio does not certify dispensability. A stronger follow-up would equalize removed energy, localize the affected heads and compare individual source-bit responses.

## Reproduction

Python 3.12.16, PyTorch 2.15.0+cu132 on CPU only, one thread per worker, eight workers, deterministic algorithms, local synthetic data, no downloads. From this campaign directory each command writes the same canonical JSON. The guard and interpreter are included in timings. Output excludes time, uses sorted keys and finite compact JSON plus a final newline. The three saved byte streams compared equal. AST scan found zero bare assertions.

| Mode | Seconds | Byte comparison |
| --- | ---: | --- |
| `-I -B` | 42.755 | reference |
| `-I -O -B` | 47.605 | identical |
| `-I -B -W error` | 43.784 | identical |

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
run_w6a_probe() {
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" "$@" scripts/probe_w6a_depth_phase_and_spectral_law.py
}
run_w6a_probe -I -B
sha256sum w6a_results.json
run_w6a_probe -I -O -B
sha256sum w6a_results.json
run_w6a_probe -I -B -W error
sha256sum w6a_results.json
```

Script SHA-256 `b028844208b9fdced934d9dd943fd9613e58c8ff4b8a01d7c0dc1d37fab272a2`  
JSON SHA-256 `5687c01f20ff5a13930ba03c2c7ac15ff7ca3c6610e8774a849061d1fa4abac6`

## Appendix A · Final outcomes by training seed

| Run | Seed | CE | Acc | Close | Copy | Growth | Cos | Corr | Cross | C-cross | N-cross | R/I | r_eff | σ₁/med |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A2 | 0 | 0.4256 | 0.7775 | 1.0000 | 1.0000 | 1.5941 | 0.2501 | 0.0861 | 0.3050 | 0.2100 | 0.3135 | 10.0159 | 7.2760 | 18.2148 |
| A2 | 1 | 0.4271 | 0.7677 | 1.0000 | 1.0000 | 1.5691 | 0.2359 | 0.1073 | 0.3361 | 0.0284 | 0.3758 | 7.3590 | 7.4217 | 18.1108 |
| M2 | 0 | 0.4255 | 0.7731 | 1.0000 | 1.0000 | 4.0722 | 0.2115 | 0.4119 | 0.4477 | 0.3351 | 0.4684 | 2.5482 | 14.4107 | 2.2012 |
| M2 | 1 | 0.4263 | 0.7673 | 1.0000 | 1.0000 | 3.8848 | 0.2049 | 0.3566 | 0.3613 | 0.1936 | 0.3806 | 2.1766 | 14.4523 | 2.2296 |
| A4 | 0 | 0.4260 | 0.7739 | 1.0000 | 1.0000 | 2.8276 | 0.2344 | 0.1205 | 0.3618 | 0.1671 | 0.3838 | 4.9047 | 7.7811 | 16.6903 |
| A4 | 1 | 0.4265 | 0.7702 | 1.0000 | 1.0000 | 2.7884 | 0.2163 | 0.1218 | 0.3468 | 0.1882 | 0.3691 | 5.2886 | 7.2528 | 17.9460 |
| M4 | 0 | 0.4254 | 0.7756 | 1.0000 | 1.0000 | 8.6202 | 0.1337 | 0.2690 | 0.2543 | 0.1109 | 0.2814 | 2.5764 | 14.5397 | 2.1942 |
| M4 | 1 | 0.4269 | 0.7689 | 1.0000 | 1.0000 | 8.7656 | 0.1800 | 0.2962 | 0.4321 | 0.3394 | 0.4467 | 2.8162 | 14.5488 | 2.1742 |
| A8 | 0 | 0.4254 | 0.7773 | 1.0000 | 1.0000 | 4.4016 | 0.2349 | 0.2261 | 0.4094 | 0.2324 | 0.4422 | 2.7245 | 8.1466 | 14.6395 |
| A8 | 1 | 0.4262 | 0.7689 | 1.0000 | 1.0000 | 4.0056 | 0.2157 | 0.1352 | 0.4161 | 0.3021 | 0.4314 | 2.5878 | 7.8650 | 15.3528 |
| M8 | 0 | 0.4259 | 0.7738 | 1.0000 | 0.9995 | 16.7082 | 0.1808 | 0.2013 | 0.3307 | 0.2200 | 0.3690 | 2.2912 | 14.7458 | 1.9332 |
| M8 | 1 | 0.4264 | 0.7704 | 1.0000 | 1.0000 | 16.8156 | 0.1985 | 0.3308 | 0.4539 | 0.2846 | 0.5180 | 2.1576 | 14.6958 | 1.9758 |
| A12 | 0 | 0.4253 | 0.7739 | 1.0000 | 1.0000 | 5.4814 | 0.1812 | 0.1648 | 0.3656 | 0.2330 | 0.3822 | 3.4699 | 8.4093 | 14.2184 |
| A12 | 1 | 0.4424 | 0.7663 | 1.0000 | 0.9888 | 4.9651 | 0.2355 | 0.2564 | 0.4570 | 0.3465 | 0.4775 | 5.3497 | 8.1966 | 14.9488 |
| M12 | 0 | 0.4256 | 0.7748 | 1.0000 | 1.0000 | 26.8425 | 0.1961 | 0.1677 | 0.3845 | 0.2649 | 0.4308 | 2.2130 | 14.7914 | 1.8764 |
| M12 | 1 | 0.4272 | 0.7709 | 1.0000 | 1.0000 | 24.6551 | 0.1842 | 0.2610 | 0.3572 | 0.2315 | 0.3988 | 2.2381 | 14.8345 | 1.8296 |
| A12s | 0 | 0.4253 | 0.7782 | 1.0000 | 1.0000 | 2.9552 | 0.1998 | 0.2041 | 0.4820 | 0.4151 | 0.4923 | 4.7548 | 7.1122 | 19.9874 |
| A12s | 1 | 0.4262 | 0.7687 | 1.0000 | 1.0000 | 3.0991 | 0.1629 | 0.0819 | 0.4321 | 0.4499 | 0.4305 | 4.8191 | 7.0358 | 20.3320 |
| M12s | 0 | 0.4256 | 0.7734 | 1.0000 | 1.0000 | 9.4606 | 0.1958 | 0.3048 | 0.3702 | 0.2451 | 0.4034 | 2.7533 | 14.7585 | 1.9324 |
| M12s | 1 | 0.4268 | 0.7709 | 0.9995 | 1.0000 | 8.8984 | 0.2034 | 0.3430 | 0.4503 | 0.3867 | 0.4676 | 2.7783 | 14.7542 | 1.9422 |
| S4 | 0 | 0.4268 | 0.7728 | 1.0000 | 1.0000 | 3.8428 | 0.0411 | 0.0032 | 0.0238 | -0.0453 | 0.0375 | 3.7470 | 8.5724 | 13.3982 |
| S4 | 1 | 0.4455 | 0.7626 | 1.0000 | 0.9785 | 3.8740 | 0.0958 | -0.1246 | 0.1065 | 0.0917 | 0.1101 | 2.7295 | 8.1368 | 15.9827 |
| Ac4 | 0 | 0.4266 | 0.7756 | 1.0000 | 1.0000 | 2.7087 | 0.0841 | 0.1308 | 0.1799 | 0.1290 | 0.1830 | 12.4662 | 3.9475 | 161.5034 |
| Ac4 | 1 | 0.4278 | 0.7694 | 1.0000 | 1.0000 | 2.4389 | 0.0650 | -0.1599 | 0.0538 | -0.0698 | 0.0676 | 29.0661 | 4.1710 | 105.4269 |
| Mc4 | 0 | 0.4248 | 0.7736 | 1.0000 | 1.0000 | 1.4245 | 0.1683 | 0.4123 | 0.3215 | 0.2920 | 0.3179 | 2.4120 | 14.3601 | 2.4168 |
| Mc4 | 1 | 0.4276 | 0.7707 | 1.0000 | 1.0000 | 1.3184 | 0.1462 | 0.3746 | 0.3008 | 0.1600 | 0.3384 | 2.1172 | 14.1922 | 2.6346 |
| Sc4 | 0 | 0.4266 | 0.7751 | 1.0000 | 1.0000 | 2.7017 | 0.0904 | 0.2319 | 0.1396 | -0.0421 | 0.1481 | 28.7410 | 3.2207 | 266.9450 |
| Sc4 | 1 | 0.4311 | 0.7719 | 1.0000 | 1.0000 | 2.6629 | 0.0611 | 0.1012 | 0.1405 | 0.1256 | 0.1531 | 94.7301 | 3.9318 | 320.2572 |
| Ec4 | 0 | 0.4322 | 0.7738 | 0.9985 | 1.0000 | 3.0810 | 0.1465 | 0.0203 | 0.0194 | 0.1687 | -0.0112 | 33.0141 | 3.4842 | 175.5108 |
| Ec4 | 1 | 0.4584 | 0.7542 | 1.0000 | 0.9561 | 2.7243 | 0.1116 | -0.1088 | 0.1263 | 0.1554 | 0.1512 | 62.5488 | 2.9870 | 326.6432 |

## Appendix B · Full depth profiles

Each row averages the two training seeds. Radius is the incoming mean token norm. Lens-CE and Lens-Acc apply the trained final norm and head to that block’s **output** with no further blocks. They are intermediate readouts without refitting. The last row of each run recovers its held-out performance. The JSON also gives lens scores by target type, split radii, individual heads and per-step O/V update norms in layer order, O then V.

| Run | ℓ/L | Lens-CE | Lens-Acc | Radius | Cos | Corr | Cross | C-cos | C-corr | C-cross | N-cos | N-corr | N-cross | R/I | r_eff | σ₁/med |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A2 | 0/2 | 0.5900 | 0.7019 | 7.9982 | 0.2122 | 0.1642 | 0.3206 | 0.1315 | 0.1106 | 0.1245 | 0.2553 | 0.0679 | 0.3489 | 9.77 | 7.61 | 16.36 |
| A2 | 1/2 | 0.4264 | 0.7726 | 12.6500 | 0.2738 | 0.0291 | 0.3205 | 0.1982 | 0.0798 | 0.1139 | 0.3141 | -0.0957 | 0.3405 | 7.60 | 7.09 | 19.96 |
| M2 | 0/2 | 0.4916 | 0.7536 | 8.0171 | 0.2360 | 0.1267 | 0.3405 | 0.1582 | -0.0602 | 0.2103 | 0.2776 | 0.0850 | 0.3729 | 1.97 | 14.29 | 2.29 |
| M2 | 1/2 | 0.4259 | 0.7702 | 31.8963 | 0.1804 | 0.6418 | 0.4685 | -0.0256 | -0.1656 | 0.3184 | 0.2902 | 0.6604 | 0.4761 | 2.75 | 14.57 | 2.14 |
| A4 | 0/4 | 0.7238 | 0.6124 | 8.0082 | 0.2138 | 0.2731 | 0.3786 | 0.1403 | 0.0421 | 0.0561 | 0.2531 | 0.2423 | 0.4263 | 8.72 | 8.23 | 14.09 |
| A4 | 1/4 | 0.4547 | 0.7627 | 10.6625 | 0.2588 | 0.2223 | 0.4449 | 0.2221 | 0.1102 | 0.1572 | 0.2784 | 0.1137 | 0.4800 | 7.06 | 7.28 | 18.16 |
| A4 | 2/4 | 0.4276 | 0.7724 | 16.4350 | 0.1918 | 0.0200 | 0.2637 | 0.1374 | -0.1132 | 0.1981 | 0.2209 | -0.0908 | 0.2728 | 3.13 | 7.76 | 16.48 |
| A4 | 3/4 | 0.4262 | 0.7721 | 22.4869 | 0.2421 | 0.1582 | 0.4039 | 0.1581 | -0.3062 | 0.2297 | 0.2869 | 0.0448 | 0.4176 | 2.35 | 7.82 | 15.77 |
| M4 | 0/4 | 0.7516 | 0.6962 | 7.9877 | 0.2862 | 0.1414 | 0.3778 | 0.2219 | -0.0730 | 0.1756 | 0.3205 | 0.1486 | 0.4324 | 1.78 | 14.25 | 2.31 |
| M4 | 1/4 | 0.4840 | 0.7703 | 29.8569 | 0.1603 | 0.2319 | 0.3919 | 0.0938 | 0.0237 | 0.3311 | 0.1957 | 0.2116 | 0.4064 | 2.64 | 14.31 | 2.47 |
| M4 | 2/4 | 0.4314 | 0.7718 | 48.8965 | 0.1534 | 0.3334 | 0.2944 | 0.0428 | 0.0953 | 0.1193 | 0.2123 | 0.2880 | 0.3216 | 2.76 | 14.78 | 1.90 |
| M4 | 3/4 | 0.4262 | 0.7722 | 69.4355 | 0.3092 | 0.6893 | 0.5971 | 0.1528 | 0.1054 | 0.2141 | 0.3925 | 0.6836 | 0.6530 | 2.71 | 14.93 | 1.74 |
| A8 | 0/8 | 0.8834 | 0.5470 | 8.0245 | 0.1812 | 0.2228 | 0.2942 | 0.1122 | -0.0437 | 0.0352 | 0.2180 | 0.2083 | 0.3403 | 7.12 | 9.38 | 10.03 |
| A8 | 1/8 | 0.6012 | 0.6986 | 9.4338 | 0.2074 | 0.1371 | 0.4219 | 0.1541 | -0.1047 | 0.1808 | 0.2359 | 0.0780 | 0.4678 | 7.52 | 7.95 | 15.78 |
| A8 | 2/8 | 0.4874 | 0.7541 | 12.6922 | 0.2230 | -0.0220 | 0.3530 | 0.1850 | -0.0822 | 0.2883 | 0.2432 | -0.1281 | 0.3651 | 4.14 | 7.02 | 19.20 |
| A8 | 3/8 | 0.4508 | 0.7640 | 16.6257 | 0.2660 | 0.2588 | 0.4860 | 0.2059 | -0.3026 | 0.3505 | 0.2981 | 0.1857 | 0.5072 | 2.83 | 8.00 | 15.21 |
| A8 | 4/8 | 0.4352 | 0.7688 | 21.0238 | 0.2159 | 0.2427 | 0.4623 | 0.1227 | -0.0809 | 0.2810 | 0.2656 | 0.1813 | 0.4938 | 1.64 | 8.23 | 13.45 |
| A8 | 5/8 | 0.4280 | 0.7711 | 25.1054 | 0.1963 | 0.2431 | 0.3495 | 0.0968 | -0.2968 | 0.1492 | 0.2494 | 0.1850 | 0.3811 | 2.02 | 8.77 | 12.13 |
| A8 | 6/8 | 0.4261 | 0.7725 | 29.0291 | 0.1628 | 0.0300 | 0.3340 | 0.0932 | -0.3354 | 0.2272 | 0.1999 | -0.0561 | 0.3436 | 2.18 | 7.63 | 17.07 |
| A8 | 7/8 | 0.4258 | 0.7731 | 33.7323 | 0.2420 | 0.2254 | 0.5416 | 0.1718 | -0.1194 | 0.2178 | 0.2794 | 0.1355 | 0.5757 | 1.91 | 8.10 | 14.83 |
| M8 | 0/8 | 0.8381 | 0.6748 | 7.9845 | 0.2802 | 0.2040 | 0.3321 | 0.2192 | -0.0168 | 0.1163 | 0.3127 | 0.2274 | 0.4012 | 1.62 | 14.20 | 2.32 |
| M8 | 1/8 | 0.6885 | 0.7356 | 26.6549 | 0.2264 | 0.1334 | 0.3925 | 0.1945 | -0.0291 | 0.3161 | 0.2434 | 0.1660 | 0.4214 | 2.12 | 14.36 | 2.38 |
| M8 | 2/8 | 0.5712 | 0.7570 | 42.6059 | 0.1892 | 0.0402 | 0.3509 | 0.1775 | 0.0717 | 0.2804 | 0.1955 | 0.0234 | 0.3845 | 2.00 | 14.43 | 2.21 |
| M8 | 3/8 | 0.4971 | 0.7668 | 59.0490 | 0.1644 | 0.2123 | 0.3266 | 0.1050 | 0.0053 | 0.2172 | 0.1962 | 0.2563 | 0.3720 | 2.16 | 14.69 | 1.95 |
| M8 | 4/8 | 0.4505 | 0.7674 | 75.3380 | 0.1923 | 0.2882 | 0.4327 | 0.1079 | 0.1991 | 0.2737 | 0.2374 | 0.2756 | 0.4936 | 2.20 | 14.80 | 1.87 |
| M8 | 5/8 | 0.4323 | 0.7704 | 92.4346 | 0.2126 | 0.5234 | 0.4590 | 0.0971 | -0.0319 | 0.2378 | 0.2743 | 0.5581 | 0.5238 | 2.54 | 14.96 | 1.78 |
| M8 | 6/8 | 0.4274 | 0.7711 | 112.0630 | 0.2717 | 0.5408 | 0.5859 | 0.1353 | 0.1083 | 0.2198 | 0.3444 | 0.5300 | 0.6729 | 2.54 | 15.01 | 1.72 |
| M8 | 7/8 | 0.4262 | 0.7721 | 133.8356 | 0.3142 | 0.4936 | 0.5746 | 0.2142 | 0.1365 | 0.3185 | 0.3675 | 0.4939 | 0.6461 | 2.63 | 15.04 | 1.72 |
| A12 | 0/12 | 0.9386 | 0.5409 | 8.0359 | 0.1631 | 0.2100 | 0.2275 | 0.0613 | 0.0143 | 0.0382 | 0.2174 | 0.1784 | 0.2628 | 7.30 | 9.90 | 9.15 |
| A12 | 1/12 | 0.7660 | 0.6248 | 9.1421 | 0.1498 | 0.1368 | 0.3638 | 0.0789 | -0.0453 | 0.2222 | 0.1876 | 0.1206 | 0.4039 | 4.57 | 8.93 | 12.19 |
| A12 | 2/12 | 0.5799 | 0.7120 | 11.2412 | 0.1857 | 0.0093 | 0.3380 | 0.1634 | -0.0182 | 0.2841 | 0.1976 | -0.0683 | 0.3506 | 6.32 | 6.85 | 19.25 |
| A12 | 3/12 | 0.4822 | 0.7558 | 14.3804 | 0.2606 | 0.2507 | 0.4444 | 0.2417 | 0.1202 | 0.3667 | 0.2706 | 0.2111 | 0.4567 | 5.99 | 7.32 | 19.18 |
| A12 | 4/12 | 0.4563 | 0.7672 | 18.0853 | 0.1990 | 0.2624 | 0.4786 | 0.1948 | 0.0960 | 0.4024 | 0.2012 | 0.2540 | 0.4930 | 4.94 | 7.64 | 17.98 |
| A12 | 5/12 | 0.4465 | 0.7690 | 21.5830 | 0.1962 | 0.2162 | 0.3361 | 0.1488 | -0.0348 | 0.2085 | 0.2215 | 0.2244 | 0.3694 | 4.77 | 8.87 | 11.94 |
| A12 | 6/12 | 0.4423 | 0.7708 | 24.9333 | 0.2095 | 0.0546 | 0.3393 | 0.2125 | -0.1104 | 0.3790 | 0.2079 | 0.0263 | 0.3283 | 3.45 | 9.09 | 11.99 |
| A12 | 7/12 | 0.4393 | 0.7711 | 28.3139 | 0.2159 | 0.4438 | 0.5622 | 0.1159 | -0.1664 | 0.2234 | 0.2692 | 0.4199 | 0.6140 | 3.72 | 8.51 | 12.72 |
| A12 | 8/12 | 0.4364 | 0.7715 | 31.7156 | 0.1692 | 0.0361 | 0.3070 | 0.1036 | -0.1745 | 0.1585 | 0.2041 | -0.0476 | 0.3176 | 3.59 | 8.39 | 13.68 |
| A12 | 9/12 | 0.4350 | 0.7714 | 35.5162 | 0.1389 | 0.3703 | 0.3977 | 0.0513 | 0.1942 | -0.1870 | 0.1856 | 0.2883 | 0.4702 | 3.40 | 8.63 | 13.64 |
| A12 | 10/12 | 0.4343 | 0.7709 | 38.5462 | 0.1398 | 0.1332 | 0.4248 | 0.0579 | -0.4188 | 0.0276 | 0.1835 | 0.0718 | 0.4610 | 3.63 | 7.80 | 15.27 |
| A12 | 11/12 | 0.4339 | 0.7701 | 41.9761 | 0.1868 | 0.1529 | 0.4212 | 0.0802 | -0.0451 | 0.0084 | 0.2436 | 0.0494 | 0.4481 | 3.18 | 8.12 | 13.97 |
| M12 | 0/12 | 1.0870 | 0.6020 | 7.9953 | 0.3151 | 0.4116 | 0.4047 | 0.2800 | 0.3916 | 0.2233 | 0.3338 | 0.3556 | 0.4594 | 1.74 | 14.22 | 2.36 |
| M12 | 1/12 | 0.8701 | 0.6992 | 25.3493 | 0.2211 | 0.1864 | 0.3424 | 0.2051 | 0.0935 | 0.3148 | 0.2297 | 0.2138 | 0.3548 | 1.90 | 14.20 | 2.42 |
| M12 | 2/12 | 0.7220 | 0.7255 | 41.6273 | 0.1890 | 0.2179 | 0.3053 | 0.1916 | 0.1341 | 0.3212 | 0.1876 | 0.2490 | 0.2938 | 1.89 | 14.37 | 2.35 |
| M12 | 3/12 | 0.6247 | 0.7397 | 57.3393 | 0.1726 | 0.1093 | 0.2416 | 0.1675 | -0.0367 | 0.2627 | 0.1753 | 0.1627 | 0.2301 | 2.27 | 14.57 | 2.12 |
| M12 | 4/12 | 0.5481 | 0.7555 | 73.3710 | 0.1702 | 0.0606 | 0.3281 | 0.1075 | 0.0907 | 0.2415 | 0.2036 | 0.0700 | 0.3760 | 1.88 | 14.73 | 1.86 |
| M12 | 5/12 | 0.4933 | 0.7672 | 89.9316 | 0.1445 | 0.0585 | 0.2854 | 0.0812 | -0.1122 | 0.2163 | 0.1783 | 0.1167 | 0.3192 | 2.35 | 14.84 | 1.85 |
| M12 | 6/12 | 0.4565 | 0.7717 | 106.5722 | 0.1871 | 0.3292 | 0.4009 | 0.1091 | 0.0252 | 0.2347 | 0.2287 | 0.3311 | 0.4612 | 2.52 | 14.85 | 1.81 |
| M12 | 7/12 | 0.4389 | 0.7740 | 124.6267 | 0.2483 | 0.2808 | 0.4898 | 0.1628 | 0.0524 | 0.3697 | 0.2939 | 0.2511 | 0.5300 | 2.25 | 14.94 | 1.75 |
| M12 | 8/12 | 0.4317 | 0.7734 | 143.9331 | 0.2180 | 0.4475 | 0.4794 | 0.1146 | 0.0562 | 0.1642 | 0.2731 | 0.4431 | 0.5724 | 2.09 | 14.95 | 1.72 |
| M12 | 9/12 | 0.4286 | 0.7732 | 163.5526 | 0.2512 | 0.5424 | 0.5415 | 0.1606 | -0.2812 | 0.1723 | 0.2995 | 0.5936 | 0.6339 | 2.36 | 14.96 | 1.73 |
| M12 | 10/12 | 0.4270 | 0.7731 | 183.3398 | 0.2934 | 0.4462 | 0.6308 | 0.2089 | 0.0224 | 0.3052 | 0.3385 | 0.4207 | 0.7186 | 2.51 | 14.96 | 1.76 |
| M12 | 11/12 | 0.4264 | 0.7728 | 205.8729 | 0.3012 | 0.4064 | 0.6485 | 0.1966 | 0.2089 | 0.3662 | 0.3570 | 0.3984 | 0.7290 | 2.91 | 15.01 | 1.75 |
| A12s | 0/12 | 0.8934 | 0.5392 | 8.0098 | 0.1686 | 0.2806 | 0.3905 | 0.0843 | -0.0399 | 0.0122 | 0.2136 | 0.2932 | 0.4606 | 14.72 | 7.96 | 16.35 |
| A12s | 1/12 | 0.6991 | 0.6644 | 8.4753 | 0.1226 | 0.3671 | 0.5032 | 0.0439 | 0.0257 | 0.1405 | 0.1646 | 0.3170 | 0.5496 | 9.84 | 7.53 | 17.93 |
| A12s | 2/12 | 0.5977 | 0.7126 | 9.2988 | 0.1124 | 0.1847 | 0.3819 | 0.0491 | -0.1159 | 0.2191 | 0.1461 | 0.1650 | 0.4185 | 3.48 | 7.49 | 17.32 |
| A12s | 3/12 | 0.4888 | 0.7593 | 10.3586 | 0.1632 | 0.2708 | 0.5970 | 0.1118 | -0.1560 | 0.4547 | 0.1906 | 0.1811 | 0.6154 | 5.03 | 6.31 | 24.47 |
| A12s | 4/12 | 0.4622 | 0.7598 | 11.8256 | 0.1842 | 0.1055 | 0.4942 | 0.1577 | -0.0039 | 0.5241 | 0.1984 | 0.0533 | 0.4888 | 10.40 | 6.42 | 23.78 |
| A12s | 5/12 | 0.4404 | 0.7728 | 13.4015 | 0.1486 | 0.1561 | 0.4198 | 0.1173 | 0.0594 | 0.3264 | 0.1653 | 0.0653 | 0.4395 | 4.51 | 6.93 | 20.07 |
| A12s | 6/12 | 0.4314 | 0.7720 | 14.8892 | 0.2011 | -0.0706 | 0.3293 | 0.2184 | -0.2271 | 0.4942 | 0.1918 | -0.1108 | 0.3044 | 3.25 | 6.80 | 21.09 |
| A12s | 7/12 | 0.4291 | 0.7725 | 16.6863 | 0.2226 | 0.3126 | 0.5224 | 0.1834 | -0.1185 | 0.3751 | 0.2435 | 0.2672 | 0.5454 | 2.22 | 8.34 | 13.85 |
| A12s | 8/12 | 0.4275 | 0.7719 | 18.3832 | 0.1684 | 0.0835 | 0.3798 | 0.1426 | -0.2770 | 0.4203 | 0.1821 | 0.0269 | 0.3747 | 3.32 | 7.65 | 17.71 |
| A12s | 9/12 | 0.4265 | 0.7731 | 20.3653 | 0.1923 | 0.1115 | 0.4222 | 0.1224 | -0.2142 | 0.3101 | 0.2296 | 0.0126 | 0.4360 | 3.95 | 6.91 | 21.19 |
| A12s | 10/12 | 0.4261 | 0.7724 | 22.3968 | 0.1948 | 0.1386 | 0.4411 | 0.1204 | -0.1860 | 0.1630 | 0.2344 | 0.0461 | 0.4723 | 2.11 | 7.46 | 18.14 |
| A12s | 11/12 | 0.4257 | 0.7734 | 24.2470 | 0.1818 | 0.0608 | 0.3793 | 0.0920 | -0.2594 | 0.2544 | 0.2297 | -0.0130 | 0.3900 | 2.94 | 6.90 | 21.27 |
| M12s | 0/12 | 0.8157 | 0.6249 | 7.9664 | 0.2372 | 0.1212 | 0.1061 | 0.1640 | -0.0634 | -0.0346 | 0.2763 | 0.1620 | 0.1740 | 1.90 | 14.06 | 2.47 |
| M12s | 1/12 | 0.7230 | 0.6906 | 12.5045 | 0.1968 | 0.1143 | 0.4660 | 0.1271 | 0.3263 | 0.4646 | 0.2340 | -0.0223 | 0.4669 | 2.49 | 14.13 | 2.51 |
| M12s | 2/12 | 0.6345 | 0.7326 | 18.0969 | 0.2038 | 0.1994 | 0.4918 | 0.1394 | 0.0298 | 0.3572 | 0.2382 | 0.1615 | 0.5349 | 2.13 | 14.17 | 2.57 |
| M12s | 3/12 | 0.5522 | 0.7547 | 23.4781 | 0.1717 | 0.1418 | 0.4091 | 0.1084 | 0.1013 | 0.3131 | 0.2056 | 0.0979 | 0.4451 | 2.35 | 14.60 | 2.10 |
| M12s | 4/12 | 0.4892 | 0.7680 | 28.4686 | 0.2225 | 0.1621 | 0.4172 | 0.1474 | 0.0791 | 0.3871 | 0.2626 | 0.1724 | 0.4299 | 2.91 | 14.64 | 2.10 |
| M12s | 5/12 | 0.4589 | 0.7694 | 33.9646 | 0.1652 | 0.3323 | 0.3044 | 0.0939 | 0.2606 | 0.2409 | 0.2032 | 0.3060 | 0.3252 | 2.39 | 14.71 | 1.94 |
| M12s | 6/12 | 0.4442 | 0.7690 | 39.4459 | 0.1971 | 0.3397 | 0.3933 | 0.1131 | 0.1679 | 0.3677 | 0.2419 | 0.3181 | 0.3990 | 3.08 | 14.82 | 1.91 |
| M12s | 7/12 | 0.4346 | 0.7710 | 45.1508 | 0.2130 | 0.4381 | 0.4862 | 0.1124 | 0.3719 | 0.3577 | 0.2666 | 0.3883 | 0.5162 | 2.96 | 14.90 | 1.80 |
| M12s | 8/12 | 0.4299 | 0.7705 | 51.2791 | 0.2278 | 0.5296 | 0.4515 | 0.0901 | 0.1720 | 0.2286 | 0.3013 | 0.5048 | 0.4974 | 2.91 | 14.87 | 1.78 |
| M12s | 9/12 | 0.4277 | 0.7704 | 57.9449 | 0.2983 | 0.7265 | 0.6015 | 0.1507 | 0.1481 | 0.3443 | 0.3771 | 0.7436 | 0.6538 | 3.06 | 14.97 | 1.72 |
| M12s | 10/12 | 0.4267 | 0.7713 | 65.2043 | 0.3240 | 0.5680 | 0.5705 | 0.1839 | 0.2365 | 0.3134 | 0.3988 | 0.5458 | 0.6304 | 2.58 | 14.96 | 1.71 |
| M12s | 11/12 | 0.4262 | 0.7722 | 73.1293 | 0.3533 | 0.5319 | 0.6134 | 0.2112 | -0.1345 | 0.3367 | 0.4290 | 0.5353 | 0.6754 | 2.97 | 14.99 | 1.72 |
