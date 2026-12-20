# W5-A · Which parts of W4-A survive controlled training?

LPI-207 / LPI-209 · [Probe](scripts/probe_w5a_2x2_causal_arrangement.py) · [Canonical results](w5a_results.json) · [Receipt](RECEIPT_W5A.md) · [W4-A definitions](SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md)

**Keep shell initialization as a candidate for protecting the first block.** It lowered single-site sphere-lock KL and L0-only 4-bit KL in all six within-optimizer seed pairs. Full-model 4-bit KL was essentially unchanged on average for AdamW and fell by a factor of 3.94 for Muon, with one Muon seed moving the other way. Neither result guarantees an accuracy improvement. The largest actionable vulnerability here was quantizing Muon's first query and key projections.

**The pretrained observations separate.** Entry inflation responds to both factors with a large interaction. The optimizer recipe separates eigenvalue ratios much more than head skew. All twelve trained models show positive middle-layer write cosine and positive pooled radial cross. The clearest sign reversal appears when restricting to copy targets. The four treatments identify finite training contrasts on this task. They cannot assign the causes of Qwen, SmolLM or Hone behavior.

## Design and controls

- Four causal sequential pre-RMSNorm blocks, width 64, four independent 16-dimensional heads, RoPE base 10000 on Q and K, scale 1/4, GELU MLP 64→192→64. Two learned RMS gains per block and one final gain, ε=10⁻⁶. Untied linear 64-way readout. No dropout, biases or additive positions. All matrices start iid Gaussian SD .02 before the shell treatment. Gains start at one. Only the embedding rows are normalized to radius 8 once in shell cells. They remain trainable. Standard radius .16 is approximate.
- Each seed resets the CPU generator before each cell. Body, gains, head, token directions, training examples, order, steps and validation panel are paired. The script checks initial nonembedding and data hashes within seed. Three fresh controls are the standard initial states at seeds 0, 1 and 2. Their OV matrices also serve as the shell weights' initial controls. Their activation statistics describe only the small-radius initialization.
- Each seed takes 320 updates of 16 complete sequences, for 117,760 predicted tokens per model. Loss covers all 23 targets equally. AdamW uses β=(.9,.95), ε=10⁻⁸ and decay .01. Embedding, all gains and readout always use peak LR .007. A uses .003 for the remaining 24 matrices. M uses .022 there with decoupled decay .01 and Nesterov momentum v←.95v+g, G=g+.95v. Each projection has its own momentum and polynomial. Stacking by shape only batches the operations.
- For each G, transpose tall matrices, divide by Frobenius norm plus 10⁻⁷, then take exactly five FP32 steps X←3.4445X+(−4.775P+2.0315P²)X with P=XXᵀ. Undo transpose and multiply update by √max(1,rows/cols). This is the five-step Muon approximation. At step t=1…320 all peak rates multiply by min(1,t/15,.1+(320−t)/112). No clipping or checkpoint selection. A separate seed-9 pilot on 128 reserved examples gave A_std/A_shell/M_std/M_shell CE .42324/.42307/.42334/.42445. Rates and steps carried over unchanged.
- FP32 model and CE, FP64 geometry, eigenspectra and forward KL reductions. Tables show mean±sample SD over three training seeds, with accuracy as a fraction and signed loss of accuracy in percentage points (pp). Positive drop means worse. KL is mean D(clean ‖ intervention) over the full vocabulary, in nats per target. Values in the JSON retain unrounded precision.

## 1 · Learning and identification

**T1 — Can a cheap position rule solve this?** Each example draws eight two-bit values xᵢ for i=0…7. The token stream first pushes eight typed opens 4i+xᵢ. It then pops the stack in reverse with tokens 32+2i+⌊xᵢ/2⌋, and finally reads out 48+2i+(xᵢ mod 2) in forward order. Thus the two bracket types are nested at fixed depth eight. The payload copy spans 16 token indices. Tags expose the slot and phase, while the high bit in each close leaves the low bit unrevealed. First token is context. A seeded permutation (51234) of all 65,536 words reserves indices [0,256) for validation and [256,512) for development. Seeds 701+s permute the remainder and take 5,120 distinct training words. No validation word occurs in training.

| Cell | loss | acc | acc_open | acc_close | acc_copy | close_paired | copy_paired |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.42516±0.000822 | 0.77423±0.00102 | 0.25818±0.00336 | 1±0 | 1±0 | 1±0 | 1±0 |
| A_shell | 0.42516±0.00104 | 0.77429±0.00148 | 0.25837±0.00486 | 1±0 | 1±0 | 1±0 | 1±0 |
| M_std | 0.42538±0.000784 | 0.77304±0.000519 | 0.25428±0.0017 | 1±0 | 1±0 | 1±0 | 1±0 |
| M_shell | 0.42557±0.000428 | 0.77446±0.000882 | 0.25893±0.0029 | 1±0 | 1±0 | 1±0 | 1±0 |
| fresh | 4.1763±0.00566 | 0.013247±0.00465 | 0.016183±0.00732 | 0.013672±0.0104 | 0.010254±0.0101 | 0±0 | 0.0008138±0.00141 |

| Cell | Seed | Initial radius | CE (nats) | Correct / 5888 | Accuracy | Close | Copy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0 | 0.1609601 | 0.42608970403671265 | 4565 | 0.7753057065217391 | 1.0 | 1.0 |
| A_std | 1 | 0.1600739 | 0.4248717725276947 | 4558 | 0.7741168478260869 | 1.0 | 1.0 |
| A_std | 2 | 0.1587148 | 0.42452386021614075 | 4553 | 0.7732676630434783 | 1.0 | 1.0 |
| A_shell | 0 | 8 | 0.4263554513454437 | 4553 | 0.7732676630434783 | 1.0 | 1.0 |
| A_shell | 1 | 8 | 0.4244440197944641 | 4569 | 0.775985054347826 | 1.0 | 1.0 |
| A_shell | 2 | 8 | 0.4246717393398285 | 4555 | 0.7736073369565217 | 1.0 | 1.0 |
| M_std | 0 | 0.1609601 | 0.42628565430641174 | 4555 | 0.7736073369565217 | 1.0 | 1.0 |
| M_std | 1 | 0.1600739 | 0.42497241497039795 | 4551 | 0.7729279891304348 | 1.0 | 1.0 |
| M_std | 2 | 0.1587148 | 0.42488667368888855 | 4549 | 0.7725883152173914 | 1.0 | 1.0 |
| M_shell | 0 | 8 | 0.42604905366897583 | 4563 | 0.7749660326086957 | 1.0 | 1.0 |
| M_shell | 1 | 8 | 0.42522814869880676 | 4563 | 0.7749660326086957 | 1.0 | 1.0 |
| M_shell | 2 | 8 | 0.4254310429096222 | 4554 | 0.7734375 | 1.0 | 1.0 |
| fresh | 0 | 0.1609601 | 4.1700544357299805 | 109 | 0.018512228260869564 | 0.02490234375 | 0.02099609375 |
| fresh | 1 | 0.1600739 | 4.181110382080078 | 57 | 0.00968070652173913 | 0.01171875 | 0.0009765625 |
| fresh | 2 | 0.1587148 | 4.177661895751953 | 68 | 0.01154891304347826 | 0.00439453125 | 0.0087890625 |

**T2 — Separate targets.** The fresh network is near ln 64 = 4.15888. The seven next opens have nearly uniform four-way uncertainty. The close and copy predictions account for 16/23 of CE and accuracy. Every trained run gets all 4,096 of those targets correct. Small overall accuracy differences come entirely from the next opens.

**T3 — Change the source.** For each deterministic target flip just its source bit in the context, keeping intervening tokens fixed. The code requires the original and counterfactual predictions both to be correct for a paired success. Every trained run scores 100% on both tests. A position-only guess cannot pass both sides. The causal mask is also checked by altering future tokens.

**T4 — What is identified?** Under independent uniform words sampled with replacement the expected Bayes CE is 7 ln(4)/23 = 0.421916, and accuracy is (16+7/4)/23 = 0.771739. Those are reference values for the generating law, not hard bounds for the finite held-out subset. Success establishes keyed reverse matching and long-range bit retrieval. Fixed tags allow direct addressing. Variable depth, untagged stack generalization and natural-language transfer remain untested.

### Paired factorial estimates

For each metric within each seed write a,b,c,d in A_std, A_shell, M_std, M_shell order. Optimizer = ((c−a)+(d−b))/2, shell = ((b−a)+(d−c))/2, interaction = (d−c)−(b−a). The last four columns are simple differences. These are raw-scale effects. The independent replication unit is the seed. Three paired observations give descriptive uncertainty only. The interaction depends on the scale chosen.

| Metric | M−A | Shell−std | Interaction | Shell in A | Shell in M | M at std | M at shell |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| loss | 0.0003161±0.00033 | 9.156e-05±0.00023 | 0.0001925±0.00062 | -4.709e-06±0.00037 | 0.0001878±0.00039 | 0.0002198±0.00013 | 0.0004123±0.00062 |
| acc | -0.0005095±0.00056 | 0.000736±0.0012 | 0.001359±0.0018 | 5.661e-05±0.002 | 0.001415±0.0006 | -0.001189±0.00051 | 0.0001698±0.0014 |
| radius | -0.06414±0.0043 | 7.32±0.013 | 0.09891±0.026 | 7.271±0.025 | 7.37±0.0075 | -0.1136±0.013 | -0.01468±0.014 |
| transverse | 51.37±2.2 | -52.62±1.8 | -92.13±4.2 | -6.549±0.28 | -98.68±3.9 | 97.44±4.3 | 5.304±0.43 |
| inflation | 51.13±2.2 | -52.37±1.8 | -92.47±4.2 | -6.132±0.29 | -98.6±3.9 | 97.37±4.3 | 4.895±0.43 |
| sphere_kl | 1.884±0.45 | -1.56±0.59 | -1.675±0.93 | -0.723±0.62 | -2.398±0.87 | 2.721±0.89 | 1.046±0.21 |
| radial_kl | 0.00347±0.0012 | -0.001067±0.0032 | 0.004541±0.0096 | -0.003337±0.0025 | 0.001204±0.0078 | 0.001199±0.0054 | 0.00574±0.0044 |
| skew | 0.002682±0.0048 | 0.004771±0.0017 | -0.00947±0.0062 | 0.009506±0.0031 | 3.574e-05±0.004 | 0.007417±0.0017 | -0.002053±0.0079 |
| re_im | -5.366±2.5 | -0.1966±0.77 | 0.6023±1.4 | -0.4977±1.5 | 0.1046±0.12 | -5.667±2.8 | -5.065±2.3 |
| cos | 0.01352±0.028 | 0.04616±0.02 | -0.09915±0.055 | 0.09573±0.031 | -0.003415±0.036 | 0.0631±0.04 | -0.03605±0.039 |
| radial_corr | 0.09759±0.089 | -0.2363±0.083 | -0.344±0.22 | -0.06429±0.19 | -0.4083±0.029 | 0.2696±0.19 | -0.07442±0.045 |
| cross | 0.06078±0.043 | -0.09009±0.026 | -0.2646±0.044 | 0.04222±0.041 | -0.2224±0.024 | 0.1931±0.058 | -0.07153±0.037 |
| L0_kl | 0.007953±0.0066 | -0.00491±0.0066 | -0.009814±0.013 | -3.48e-06±1.5e-06 | -0.009817±0.013 | 0.01286±0.012 | 0.003046±0.0049 |
| L0_drop_pp | 0.1245±0.16 | -0.04529±0.13 | -0.1585±0.27 | 0.03397±0.017 | -0.1245±0.26 | 0.2038±0.18 | 0.04529±0.24 |
| full_kl | 0.007643±0.0062 | -0.004877±0.0057 | -0.009756±0.012 | 9.478e-07±0.00046 | -0.009755±0.012 | 0.01252±0.012 | 0.002765±0.004 |
| full_drop_pp | 0.2972±0.17 | -0.07077±0.29 | 0.05095±0.22 | -0.09624±0.21 | -0.04529±0.38 | 0.2717±0.24 | 0.3227±0.15 |

| Cell | First-step-RMS | Final-weight-RMS | Net-change-RMS |
| --- | ---: | ---: | ---: |
| A_std | 0.0001999±3.7e-09 | 0.04069±0.00028 | 0.03449±0.00026 |
| A_shell | 0.0001991±4.3e-08 | 0.05972±0.00083 | 0.05385±0.00085 |
| M_std | 0.0001442±3.3e-07 | 0.2498±0.002 | 0.2488±0.002 |
| M_shell | 0.0001419±8.2e-07 | 0.212±0.0037 | 0.2091±0.0036 |

The 24-matrix first update has comparable order of magnitude, yet final Muon weight RMS is substantially larger. The optimizer factor is a **recipe including LR and scaling**. Equivalent validation skill removes gross undertraining as an explanation. Isolating the polynomial or controlling accumulated displacement would require a separate matched-update intervention. Conclusions about a universal optimizer mechanism are **FALSE_BEDROCK_SUSPECT** in W4-A terminology.

## 2 · Entry scale and causal surgery

**T1 — Measure the trained radius.** For each validation input token write x=h₀=ru, y=h₁, y−x=cu+t with u unit and t perpendicular to u. Compute b=‖t‖/r and I=‖x+t‖/r before averaging. The small embeddings grow to .65–.76. Muon also produces much larger transverse writes. Its shell mean b=6.13 is close to AdamW standard's 7.37 despite tenfold larger entry radius.

| Cell | Radius | ‖t‖ | b | I | I@.16 | I@8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.7618±0.0085 | 5.688±0.23 | 7.371±0.3 | 7.447±0.3 | 36.19±0.87 | 1.226±0.041 |
| A_shell | 8.032±0.019 | 6.611±0.36 | 0.8223±0.043 | 1.315±0.03 | 41.39±3.4 | 1.318±0.031 |
| M_std | 0.6482±0.0074 | 67.37±2.8 | 104.8±4 | 104.8±4 | 420.1±17 | 8.616±0.3 |
| M_shell | 8.018±0.0073 | 49.1±3.6 | 6.127±0.45 | 6.21±0.45 | 288.7±25 | 6.221±0.45 |
| fresh | 0.1599±0.0011 | 0.1953±0.0016 | 1.232±0.01 | 1.592±0.0071 | 1.582±0.0073 | 1±9e-06 |

**T2 — Distinguish scale from direction.** Sphere lock S=ry/‖y‖ keeps the clean output direction. Radial zero R=y−cu keeps the full transverse write. Primary KL changes only one position after L0 and scores its next token, repeated at every position. Joint KL edits every position together. The single-site calculation uses each suffix query's clean strict prefix and its own edited key/value, valid by causality. A literal replicated replay of all 23 sites on four examples per run differed by at most 9.54×10⁻⁶ in FP32 logits. Unedited suffix replay is bit-exact.

| Cell | S-site | R-site | S-joint | R-joint |
| --- | ---: | ---: | ---: | ---: |
| A_std | 0.7232±0.62 | 0.003362±0.0025 | 0.7575±0.56 | 0.004986±0.0044 |
| A_shell | 0.0001123±2.2e-05 | 2.431e-05±7.5e-06 | 0.0001074±2e-05 | 0.005912±0.0099 |
| M_std | 3.444±0.7 | 0.004561±0.0043 | 3.682±0.42 | 0.005052±0.0042 |
| M_shell | 1.047±0.21 | 0.005764±0.0044 | 1.216±0.13 | 0.01026±0.005 |
| fresh | 0.0008709±6.9e-05 | 6.039e-05±5.2e-06 | 0.001319±2.9e-05 | 6.979e-05±4.8e-06 |

**T3 — Reverse scale and scope.** Force each trained input direction to radius .16 or 8 and recompute just L0 with the weights fixed. Inflation falls in all four means, but even at 8 the M_std weights yield 8.62× versus 1.23× for A_std. So both the denominator and learned branch matter. Single-site shell protection against S is much stronger in A. For R the Muon mean rises with shell, with mixed seed signs. A_shell joint R costs more than joint S even though single-site R is cheaper. Earlier edited tokens can change later attention. The single-site ranking does not determine a joint budget.

**T4 — Separate the identity from the empirical effect.** Orthogonality yields I²=1+b² and ‖R−S‖/r ≥ I−1 by the reverse triangle inequality. Maximum observed error in I was 5.69×10⁻¹⁴ or less. A final scale-invariant norm would erase S exactly at zero ε. In a residual suffix, even a scale-invariant branch F gives sy+F(y) versus y+F(y), generally different directions for transverse F(y) and s≠1. Thus inflation alone cannot determine a KL. The raw interaction in I is −92.47×. The observed geometry contradicts an optimizer-only assignment of W4-A's entry pattern.

## 3 · OV symmetry and real versus imaginary eigenvalues

**T1 — Control the dimension.** Form B=OₕVₕ per head without QK mixing. Skew is ‖(B−Bᵀ)/2‖²_F / ‖B‖²_F. For eigenvalues of the 16×16 VₕOₕ restriction, R and J are maxima of absolute real and imaginary parts. Nonzero spectra agree by the rectangular determinant identity. Report mean head R/J. Average heads equally, then layers L1 and L2 equally to exclude both edges as in W4-A. The JSON retains every layer and head.

| Cell | Skew | R | J | Mean-R/J | Shuffled | Remove-top |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.4499±0.0039 | 0.1276±0.018 | 0.02921±0.0097 | 7.556±2.8 | 0.4907±0.0053 | 0.6414±0.043 |
| A_shell | 0.4594±0.0063 | 0.3462±0.021 | 0.0815±0.021 | 7.058±2.2 | 0.4929±0.003 | 0.6329±0.014 |
| M_std | 0.4573±0.0022 | 2.603±0.16 | 1.401±0.025 | 1.888±0.13 | 0.4888±0.0027 | 0.5009±0.0038 |
| M_shell | 0.4573±0.0017 | 1.731±0.045 | 0.8972±0.1 | 1.993±0.16 | 0.4941±0.003 | 0.511±0.0028 |
| fresh | 0.4883±0.005 | 0.0126±0.00024 | 0.009963±0.0003 | 1.307±0.068 | 0.494±0.0027 | 0.5209±0.0053 |

**T2 — Change depth and statistic.** The optimizer effect on R/J is −5.37, versus +.00268 on skew. The latter changes direction between small and shell means. The ratio separation persists across all four layers taken together. Muon has larger R and much larger J, so a smaller ratio need not mean smaller real eigenvalues.

| Cell | All-skew | All-R/J | All-cos | All-corr | All-cross |
| --- | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.4474±0.0062 | 7.734±2.9 | 0.1987±0.01 | 0.3027±0.11 | 0.261±0.036 |
| A_shell | 0.4518±0.011 | 7.521±1.6 | 0.2344±0.021 | 0.3073±0.0095 | 0.3438±0.0011 |
| M_std | 0.4523±0.0037 | 2.075±0.16 | 0.2432±0.018 | 0.6441±0.031 | 0.6099±0.036 |
| M_shell | 0.4492±0.0014 | 2.314±0.035 | 0.269±0.0094 | 0.3454±0.067 | 0.3903±0.021 |
| fresh | 0.4888±0.0043 | 1.318±0.072 | -0.00653±0.0089 | -0.001001±0.084 | 0.008728±0.055 |

**T3 — Break correspondence or remove one mode.** One deterministic row permutation of B per seed and layer preserves singular values and moves skew back toward fresh. Remove the best Frobenius signed symmetric rank-one term instead. Residual skew rises above .63 in A and to about .50–.51 in M. The original surplus relative to .5 does not survive this deletion in the cell means. Even fresh skew rises upon best-mode selection. This control measures concentration, and cannot identify a functional copying head. It does not reproduce the distributed AdamW surplus reported at larger width.

**T4 — Why the readouts diverge.** Expanding the square gives 1−2k=tr(B²)/‖B‖²_F, checked per head. For S=(B+Bᵀ)/2 the optimal coefficient on a unit vvᵀ is vᵀSv, whose largest squared magnitude is max |λ(S)|². Subtracting that mode leaves the skew numerator unchanged. Extreme eigenvalue components do not fix total energy. For instance an upper triangular shear added to a diagonal two-dimensional block leaves its eigenvalues fixed while changing skew. A real rotation block can be appended to give nonzero J. For iid isotropic O,V at initialization, row sign symmetry makes off-diagonal reciprocal terms vanish in expectation even after normalization. Exchangeable entries in squared-energy share give expected diagonal share 1/64. Expected skew is therefore 63/128≈.49219. The finite-width fresh mean .4883 is consistent with a near-half reference.

## 4 · Write opposition and the hidden sign change

**T1 — Check the common ray.** For each block use its own input unit vector u for both attention output A and MLP output B, even though B is evaluated after adding A. Verify (x+A)+B exactly. Compute token cosine, Pearson correlation of a=u·A and b=u·B, and C=2E[ab]/D with D=E[a²+b²]. C<0 indicates cancellation and C>0 reinforcement. Pool tokens within layer before averaging L1 and L2.

| Cell | Cosine | Pearson | C | Mean-product | Covariance |
| --- | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.1348±0.045 | 0.3638±0.18 | 0.2804±0.072 | 0.1568±0.038 | 0.1236±0.045 |
| A_shell | 0.2305±0.035 | 0.2995±0.027 | 0.3226±0.034 | 0.2213±0.037 | 0.1013±0.0073 |
| M_std | 0.1979±0.033 | 0.6334±0.024 | 0.4735±0.017 | 0.2768±0.025 | 0.1967±0.035 |
| M_shell | 0.1945±0.0037 | 0.2251±0.021 | 0.2511±0.014 | 0.1974±0.014 | 0.0537±0.012 |
| fresh | -0.0144±0.0066 | 0.01848±0.11 | 0.02926±0.068 | 0.0158±0.036 | 0.01346±0.096 |

**T2 — Slice by target and depth.** The 48 trained layer-average cosines are all positive. Cross is positive in every trained middle-layer seed average. The shell shift in C is +.042 in A and −.222 in M. The optimizer contrast itself changes sign, yielding interaction −.265. Target-conditioned C exposes a different pattern. A_std copy cancellation occurs in 3/3 seeds and closes cancel in 2/3. The other cells reinforce on both target classes in every seed. Each slice has its own energy denominator.

| Cell | Next-open | Next-close | Next-copy |
| --- | ---: | ---: | ---: |
| A_std | 0.3559±0.074 | -0.07324±0.11 | -0.2079±0.019 |
| A_shell | 0.3455±0.037 | 0.1868±0.047 | 0.1602±0.057 |
| M_std | 0.5141±0.014 | 0.3164±0.11 | 0.2992±0.017 |
| M_shell | 0.2543±0.024 | 0.2507±0.045 | 0.1944±0.1 |
| fresh | 0.07041±0.15 | -0.03466±0.076 | 0.06277±0.12 |

Layerwise C across all target types follows.

| Cell | L0 | L1 | L2 | L3 |
| --- | ---: | ---: | ---: | ---: |
| A_std | 0.08117±0.021 | 0.1573±0.053 | 0.4035±0.12 | 0.4022±0.029 |
| A_shell | 0.3056±0.11 | 0.4129±0.06 | 0.2323±0.033 | 0.4245±0.06 |
| M_std | 0.8122±0.055 | 0.357±0.034 | 0.5899±0.061 | 0.6803±0.072 |
| M_shell | 0.4617±0.075 | 0.2325±0.026 | 0.2696±0.034 | 0.5972±0.019 |
| fresh | -0.03337±0.022 | -0.02726±0.098 | 0.08577±0.039 | 0.009768±0.063 |

**T3 — Remove mean drift.** Replace the numerator by 2 Cov(a,b), keeping D fixed. All four pooled means remain positive, with particularly little centered reinforcement in M_shell. Fresh controls cluster nearer zero. Position conditioning can recover cancellation where global centering does not. Slot, phase and prefix length co-vary, so the slice alone cannot assign a feedback mechanism.

**T4 — No sign law.** E[(a+b)²]/D=1+C exactly, and C=(2E[a]E[b]+2 Cov(a,b))/D. The code checks the energy identity in FP64. Tangential products enter cosine but disappear from C. With writes u+2v and u−2v for orthonormal u,v, C=1 and cosine=−3/5. Reversing the second write reverses both signs. No pre-norm identity forces opposition. The pooled W4-A sign split fails here. The copy-position effect is narrower.

## 5 · Does the shell buy 4-bit robustness?

**T1 — Hold the quantizer fixed.** Round weights to the nearest integer per output row using scale max|w|/7, clamp to [−7,7], then dequantize for FP32 inference. This is symmetric signed 4-bit weight-only simulation with 15 used levels. No activation rounding or calibration. L0 covers Q,K,V,O,up,down. Full covers all 25 linear matrices including the untied head. Embedding lookup and gains stay FP32. After every intervention restore the selected weights. A final check recovers clean logits exactly. This experiment measures functional error, without hardware speed or packed storage claims.

| Cell | L0-KL | L0-pp | Full-KL | Full-pp | L0-close+copy-pp | Full-close+copy-pp |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 4.579e-06±1.35e-06 | -0.011322±0.0519 | 0.00055419±0.00019 | 0.050951±0.0449 | 0±0 | 0±0 |
| A_shell | 1.0991e-06±1.85e-07 | 0.022645±0.0354 | 0.00055513±0.000291 | -0.04529±0.231 | 0±0 | 0±0 |
| M_std | 0.012864±0.0122 | 0.19248±0.13 | 0.013075±0.0115 | 0.32269±0.247 | 0.20345±0.222 | 0.21159±0.22 |
| M_shell | 0.003047±0.00493 | 0.067935±0.25 | 0.0033202±0.00391 | 0.2774±0.136 | 0.13021±0.226 | 0.13021±0.226 |
| fresh | 0.00030769±2.88e-05 | -0.13021±0.116 | 0.0008453±8.77e-06 | 0.028306±0.0995 | -0.13835±0.185 | 0.024414±0.0846 |

**T2 — Test magnitude, sign and concentration.** Ratios below divide standard mean KL by shell mean KL. Values above one favor the shell. Counts show how often shell lowers KL within a seed. The L0 multiplicative benefits are similar despite a large additive interaction. Full-model A is flat within variability, with the seed-2 increase offsetting two decreases. Full M improves on average but worsens in seed 1. With only three seeds the 3.94× estimate is unstable. In M_std the largest 1% of token KLs account for 98% of L0 KL on average. This is a tail effect.

| KL scope | Std/shell A | A lower seeds | Std/shell M | M lower seeds |
| --- | ---: | ---: | ---: | ---: |
| sphere_kl | 6437 | 3/3 | 3.291 | 3/3 |
| radial_kl | 138.3 | 3/3 | 0.7912 | 1/3 |
| L0_kl | 4.166 | 3/3 | 4.222 | 3/3 |
| qk_kl | 3.304 | 3/3 | 5.307 | 3/3 |
| ov_kl | 4.402 | 3/3 | 0.1933 | 0/3 |
| mlp_kl | 2.843 | 3/3 | 0.298 | 0/3 |
| body_kl | 1.825 | 3/3 | 4.858 | 2/3 |
| head_kl | 0.9837 | 2/3 | 0.6005 | 0/3 |
| full_kl | 0.9983 | 2/3 | 3.938 | 2/3 |
| spare_qk_kl | 0.9965 | 2/3 | 0.5516 | 0/3 |

| Cell | L0-weight-error | L0-state-error | L0-top1%-share | Full-top1%-share | L0-flips-% | Full-flips-% |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.1102±0.0018 | 0.04948±0.0023 | 0.1429±0.042 | 0.08475±0.014 | 0.1868±0.15 | 6.329±5.2 |
| A_shell | 0.1021±0.001 | 0.03158±0.00026 | 0.1846±0.074 | 0.06018±0.0057 | 0.1472±0.043 | 7.762±4 |
| M_std | 0.1106±0.00044 | 0.1336±0.0011 | 0.9803±0.031 | 0.8344±0.23 | 0.7133±0.38 | 7.897±1.8 |
| M_shell | 0.1109±0.00053 | 0.1272±0.0048 | 0.827±0.17 | 0.4477±0.39 | 0.5718±0.11 | 12.39±1.8 |
| fresh | 0.1123±0.0012 | 0.1345±0.0011 | 0.03442±0.0036 | 0.02531±0.0016 | 18.83±1.7 | 30±0.66 |

Errors above are global Frobenius ratios relative to the corresponding clean weights or L0 output. Top shares use the largest 59 of 5,888 token KLs per run. Flips count changed argmaxes regardless of correctness. Next-open targets dominate AdamW full KL. Openings are roughly tied within each valid four-way set, so modest distribution changes can switch the argmax and even improve measured accuracy. M_shell's full flip rate exceeds M_std's despite lower mean KL. The accuracy drop shrinks only .045 pp for Muon, with paired SD .383 pp.

| Cell | Full-open | Full-close | Full-copy | L0-close | L0-copy |
| --- | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.001798±0.00062 | 6.85e-06±7.4e-07 | 1.327e-05±2.4e-06 | 3.248e-06±7.9e-07 | 6.878e-06±3.6e-06 |
| A_shell | 0.001805±0.00096 | 7.511e-06±1.4e-06 | 9.511e-06±3e-06 | 1.057e-06±1.8e-07 | 1.446e-06±5.2e-07 |
| M_std | 0.001598±0.00058 | 0.02178±0.037 | 0.01441±0.023 | 0.02362±0.041 | 0.01333±0.022 |
| M_shell | 0.002678±0.00052 | 0.0005545±0.00073 | 0.006647±0.011 | 0.0002609±0.00031 | 0.008461±0.014 |
| fresh | 0.0008773±8.7e-05 | 0.000863±2.2e-05 | 0.0007996±5.8e-05 | 0.0003228±3.2e-05 | 0.0002756±2.9e-05 |

**T3 — Localize, then spare the suspected weights.** Quantize only the indicated scope, always starting from clean weights. Body covers all four blocks without the head. QK, OV and MLP below are L0 pairs. The spare-QK condition quantizes all 23 remaining linear matrices.

| Cell | L0 | L1 | L2 | L3 | Body | Head |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 4.579e-06±1.4e-06 | 5.191e-07±2.3e-07 | 5.754e-07±5e-07 | 4.994e-07±2.8e-07 | 6.816e-06±2.3e-06 | 0.0005417±0.00018 |
| A_shell | 1.099e-06±1.9e-07 | 1.303e-06±4.6e-07 | 7.312e-07±1.4e-07 | 5.301e-07±8.4e-08 | 3.735e-06±3.4e-07 | 0.0005507±0.00029 |
| M_std | 0.01286±0.012 | 5.023e-06±1.8e-06 | 5.206e-06±2.8e-06 | 4.051e-06±6.6e-07 | 0.01247±0.012 | 0.0004744±0.0002 |
| M_shell | 0.003047±0.0049 | 2.957e-05±2.1e-05 | 1.789e-05±1.1e-05 | 1.136e-05±2.5e-06 | 0.002566±0.0038 | 0.00079±0.00012 |
| fresh | 0.0003077±2.9e-05 | 0.0001837±1.7e-05 | 0.0001189±2.2e-05 | 9.304e-05±9.7e-06 | 0.0007018±1.8e-05 | 0.0001432±7.7e-06 |

| Cell | QK | OV | MLP | Spare-QK-KL | Spare-QK-pp | Spare-QK-close+copy-pp |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 4.393e-07±2.7e-07 | 1.638e-06±5.6e-07 | 1.951e-06±5.1e-07 | 0.0005529±0.00019 | 0.04529±0.035 | 0±0 |
| A_shell | 1.33e-07±3.2e-08 | 3.722e-07±1.3e-07 | 6.864e-07±2.4e-07 | 0.0005549±0.00029 | -0.06227±0.22 | 0±0 |
| M_std | 0.01256±0.012 | 1.38e-05±1.2e-05 | 6.142e-06±3e-06 | 0.0005073±0.00018 | 0.1642±0.15 | 0±0 |
| M_shell | 0.002366±0.0038 | 7.141e-05±3.8e-05 | 2.061e-05±7.7e-06 | 0.0009197±0.00014 | 0.1529±0.074 | 0±0 |
| fresh | 2.366e-08±3e-09 | 0.0001094±1.5e-05 | 0.000193±1.6e-05 | 0.0008454±9.2e-06 | 0.02264±0.094 | 0.01628±0.07 |

- **AdamW.** Body KL falls 1.83× with shell. Head-only KL is already close to full KL. Preserving QK barely moves full KL. A larger shell protects the first block without resolving readout sensitivity.
- **Muon.** QK alone recovers most of the mean L0 KL scale. OV-only and MLP-only KL actually rise with shell in all three seeds. Sparing QK lowers full KL for all six Muon models and eliminates all measured deterministic-target accuracy loss. Under this intervention M_shell is worse than M_std in 3/3 pairs. The average residual disadvantage is consistent with higher head-only KL and smaller contributions from other weights. The result locates a vulnerability. It does not identify why QK trained this way.
- **Deployment implication for this panel.** Test mixed precision on L0 QK before relying on shell initialization alone in Muon. This spends extra precision on 8,192 of 167,936 linear weights. It is a follow-up control outside the uniform 4-bit comparison. For AdamW, retaining the head in FP32 gives the body-only row. Validate on larger untagged tasks and more seeds before generalizing.

**T4 — Why local benefits can vanish.** For logits z and perturbation δ, forward KL equals log Eₚ[exp(δ)]−Eₚ[δ] where p=softmax(z). To second order this is Varₚ(δ)/2. Even additive perturbations have covariance terms. Opposite changes can cancel exactly, and a constant logit offset costs zero. An argmax switch depends on whether pairwise changes exceed the clean margin. Neither local parameter error nor local KL determines full KL or accuracy drop. The rescue and scope tests are exploratory follow-ups to the initial table. A general shell protection law remains **FALSE_BEDROCK_SUSPECT**.

## Seed audit

| Cell | Seed | radius | transverse | inflation | sphere_kl | radial_kl |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0 | 0.75214 | 7.67751 | 7.75337 | 0.427151 | 0.00186935 |
| A_std | 1 | 0.765039 | 7.359 | 7.43098 | 1.43138 | 0.00191293 |
| A_std | 2 | 0.768117 | 7.07737 | 7.15542 | 0.310947 | 0.00630271 |
| A_shell | 0 | 8.05014 | 0.864982 | 1.34254 | 0.000104071 | 2.77214e-05 |
| A_shell | 1 | 8.01281 | 0.778187 | 1.28335 | 9.59943e-05 | 1.57017e-05 |
| A_shell | 2 | 8.03433 | 0.823776 | 1.31845 | 0.000136967 | 2.95079e-05 |
| M_std | 0 | 0.65322 | 100.413 | 100.418 | 4.14121 | 0.00925009 |
| M_std | 1 | 0.639699 | 105.671 | 105.676 | 3.44582 | 0.000852371 |
| M_std | 2 | 0.65161 | 108.342 | 108.346 | 2.74617 | 0.00357989 |
| M_shell | 0 | 8.02612 | 6.16922 | 6.25148 | 0.96938 | 0.00157279 |
| M_shell | 1 | 8.01455 | 5.65345 | 5.74348 | 0.882267 | 0.00536585 |
| M_shell | 2 | 8.01254 | 6.55714 | 6.63438 | 1.28811 | 0.0103545 |
| fresh | 0 | 0.16112 | 1.22911 | 1.59052 | 0.000817906 | 5.49884e-05 |
| fresh | 1 | 0.159016 | 1.2433 | 1.60011 | 0.00094883 | 6.0808e-05 |
| fresh | 2 | 0.159584 | 1.22321 | 1.58622 | 0.000845981 | 6.53729e-05 |

| Cell | Seed | skew | re_im | cos | radial_corr | cross | cross_close | cross_copy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0 | 0.445604 | 7.48096 | 0.0867967 | 0.427189 | 0.241411 | -0.129063 | -0.186071 |
| A_std | 1 | 0.453387 | 4.77529 | 0.142091 | 0.158013 | 0.236632 | 0.0560478 | -0.221487 |
| A_std | 2 | 0.450664 | 10.4107 | 0.175426 | 0.506207 | 0.363058 | -0.146697 | -0.2162 |
| A_shell | 0 | 0.454111 | 5.74951 | 0.213455 | 0.326882 | 0.29407 | 0.132504 | 0.128509 |
| A_shell | 1 | 0.466388 | 5.87901 | 0.20719 | 0.29929 | 0.313833 | 0.215474 | 0.126056 |
| A_shell | 2 | 0.457673 | 9.54517 | 0.270872 | 0.272371 | 0.359865 | 0.212523 | 0.225896 |
| M_std | 0 | 0.454839 | 2.03801 | 0.191893 | 0.605179 | 0.456948 | 0.382556 | 0.311454 |
| M_std | 1 | 0.459249 | 1.78271 | 0.168536 | 0.649083 | 0.472878 | 0.186692 | 0.279835 |
| M_std | 2 | 0.457819 | 1.8442 | 0.23318 | 0.645936 | 0.490542 | 0.379911 | 0.306207 |
| M_shell | 0 | 0.459249 | 2.14823 | 0.195749 | 0.218164 | 0.262244 | 0.282195 | 0.305874 |
| M_shell | 1 | 0.455956 | 2.00453 | 0.19737 | 0.20824 | 0.235978 | 0.270196 | 0.113063 |
| M_shell | 2 | 0.456809 | 1.82594 | 0.190246 | 0.248884 | 0.254963 | 0.199614 | 0.164316 |
| fresh | 0 | 0.482522 | 1.37959 | -0.0119342 | 0.130684 | 0.0855771 | -0.115531 | 0.167934 |
| fresh | 1 | 0.490703 | 1.24474 | -0.021839 | -0.0846545 | -0.0462009 | -0.0230101 | -0.0713799 |
| fresh | 2 | 0.491617 | 1.29766 | -0.00943782 | 0.00939672 | 0.0483947 | 0.0345625 | 0.0917552 |

| Cell | Seed | L0_kl | L0_drop_pp | full_kl | full_drop_pp | qk_kl | spare_qk_kl |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0 | 3.82953e-06 | 0 | 0.000504626 | 0.0169837 | 3.57788e-07 | 0.00050372 |
| A_std | 1 | 6.13939e-06 | 0.0339674 | 0.00076365 | 0.101902 | 7.43331e-07 | 0.000761662 |
| A_std | 2 | 3.76798e-06 | -0.0679348 | 0.000394282 | 0.0339674 | 2.16904e-07 | 0.000393462 |
| A_shell | 0 | 1.15518e-06 | 0.0339674 | 0.000441186 | 0.0339674 | 1.68894e-07 | 0.00044043 |
| A_shell | 1 | 8.92351e-07 | 0.0509511 | 0.000338106 | 0.13587 | 1.23993e-07 | 0.000338531 |
| A_shell | 2 | 1.24964e-06 | -0.0169837 | 0.00088611 | -0.305707 | 1.0602e-07 | 0.000885645 |
| M_std | 0 | 0.0133524 | 0.220788 | 0.0150977 | 0.0849185 | 0.0125781 | 0.000596501 |
| M_std | 1 | 0.000390552 | 0.0509511 | 0.000694405 | 0.305707 | 0.000397995 | 0.000297954 |
| M_std | 2 | 0.0248499 | 0.305707 | 0.0234327 | 0.577446 | 0.0246963 | 0.000627366 |
| M_shell | 0 | 0.00874272 | 0.356658 | 0.00781718 | 0.407609 | 0.00674527 | 0.00102102 |
| M_shell | 1 | 0.00028959 | -0.0679348 | 0.00136273 | 0.288723 | 0.000315421 | 0.000983897 |
| M_shell | 2 | 0.00010871 | -0.0849185 | 0.000780615 | 0.13587 | 3.7834e-05 | 0.000754113 |
| fresh | 0 | 0.000335962 | -0.169837 | 0.000846876 | 0.101902 | 2.12209e-08 | 0.000846998 |
| fresh | 1 | 0.000308771 | -0.220788 | 0.000853181 | -0.0849185 | 2.70723e-08 | 0.000853643 |
| fresh | 2 | 0.00027834 | 0 | 0.000835845 | 0.0679348 | 2.26932e-08 | 0.000835488 |

## Reproduction and R4

Run from the campaign directory. Use each flag set in the table in place of `-I -B` on the **venv interpreter**. Save the canonical file after each run for byte comparison. The guard command remains unchanged.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B scripts/probe_w5a_2x2_causal_arrangement.py
```

| Venv flags | Guarded seconds | Comparison |
| --- | ---: | --- |
| `-I -B` | 32.327 | reference |
| `-I -O -B` | 34.295 | byte-identical |
| `-I -B -W error` | 31.374 | byte-identical |

**PASS** in 98.001 s total including comparison overhead. Python 3.12.16, PyTorch 2.15.0+cu132, six forked CPU workers with one intra-op thread each, deterministic algorithms, no network or GPU use. Canonical JSON uses sorted keys, finite numbers, LF and no timings. Per-run metrics, raw head and layer summaries, data and parameter hashes, seed SDs and paired effects are in the JSON. Script SHA-256 `d63629d21d90c42783fd1f4ccd1e96eeec888a9c7c50a398087ee239ca15fab0`. All three JSON files SHA-256 `796550bb25efb0eef0773ec7bb790482d96c7fe2c2d3cc5a26da1587171a5f56`.
