
# W12-A · LPI-210 · Peel 5 · What transfers to the live answer?

[Probe](scripts/probe_w12a_nonlinear_sum_and_mediation.py) · [Full data](w12a_results.json) · [Receipt](RECEIPT_W12A.md) · [W11-A](SOP27_WHY_PEEL_W11A_COMPOSITIONAL_BIRTH.md)

**B and I share a late, causally effective answer signal.** At layer 23 of 28 the MLP accounts for the largest rise in nonlinear sum variance. A decoder trained only on addition residuals reads 6/7 untouched subtraction answers at this step. Adding an addition residual contrast to subtraction changes 26/42 and 23/42 live predictions there, then 38/42 and 40/42 at the peak. Both peak controls give 0/42. The finite steering result earns **CERTIFIED_BEDROCK**. An abstract, operator-invariant magnitude mechanism remains **OPEN_BOUNDARY**.

Deleting negative opposition across the sequence lowers live ADD from 34 to 19 in B and 35 to 17 in I. Deleting it at the final space alone leaves 33 and 35 correct. The large loss extends upstream of the equals sign.

## T1 · Reconstruct the readout

The first 36 rows are positive ordered additions in increasing sum and then increasing first operand. Rows 36–42 are 3−1 through 9−1. Rows 43–49 and 50–56 ask After 1 through 7 and Before 3 through 9, respectively. Answers never occur as digit tokens in their own prompts. Every prompt plus a space and each of ten candidate digits must equal its audited prefix plus exactly one answer token. No BOS or chat wrapper. For H the leading space belongs to the answer token. For the other four the space is a separate input. Counts below are greedy over the whole vocabulary or conditional on ten audited digits. ADD/SUB are out of 36/7. After and Before are each out of seven.

The native forward replays the W11-A formatted top token on every arithmetic row. Geometry error is the larger absolute difference in Exit unique fraction or centered cosine. LP error is the largest absolute true-token log probability difference. Patch replay compares an unchanged SUB trajectory through the cached suffix against the native forward across all ten answer log probabilities.


| Model | L | Last IDs at = and gap | ADD/SUB vocab | ADD/SUB ten | After vocab/ten | Before vocab/ten | After↔Before cos | Geometry error | LP error | Patch replay |
|---|---|---|---|---|---|---|---|---|---|---|
| Q | 24 | [284, 220] | 19/1 | 19/1 | 1/1 | 0/0 | 0.03643 | 6.65e-07 | 8.64e-06 | 7.74e-06 |
| B | 28 | [284, 220] | 34/7 | 34/7 | 0/0 | 0/0 | -0.13348 | 4.52e-07 | 9.90e-06 | 1.09e-05 |
| I | 28 | [284, 220] | 35/7 | 35/7 | 0/0 | 0/0 | -0.12388 | 3.47e-07 | 7.69e-06 | 7.81e-06 |
| S | 32 | [446, 216] | 3/0 | 3/0 | 0/0 | 0/0 | 0.09387 | 5.70e-07 | 9.83e-06 | 8.16e-06 |
| H | 12 | [717] | 0/0 | 0/0 | 0/1 | 0/1 | 0.04836 | 2.44e-07 | 3.25e-06 | 5.07e-06 |

| Model | After 1 is input IDs | Before 3 is input IDs | Answer IDs in 0–9 order |
|---|---|---|---|
| Q | [6025, 220, 16, 374, 220] | [10227, 220, 18, 374, 220] | [15, 16, 17, 18, 19, 20, 21, 22, 23, 24] |
| B | [6025, 220, 16, 374, 220] | [10227, 220, 18, 374, 220] | [15, 16, 17, 18, 19, 20, 21, 22, 23, 24] |
| I | [6025, 220, 16, 374, 220] | [10227, 220, 18, 374, 220] | [15, 16, 17, 18, 19, 20, 21, 22, 23, 24] |
| S | [4582, 216, 33, 314, 216] | [6121, 216, 35, 314, 216] | [32, 33, 34, 35, 36, 37, 38, 39, 40, 41] |
| H | [4835, 286, 258] | [4836, 767, 559, 258] | [1403, 286, 340, 559, 681, 699, 837, 910, 983, 994] |

The JSON stores every ID and piece, including the disjoint calibration prompts. Each relational panel varies only one argument. One-hot argument identity spans the observations, so there is no independent unique-sum statistic on either panel. Their centered cosine and layer lenses are descriptive controls.

All five tokenizers pass. Q alone gets one full-vocabulary After answer. No model gets a Before answer. Clean single-token continuations do not make these prompts a successful behavioral replication.

## T2 · Where does nonlinear sum variance appear?

Center the 36 × width ADD matrix X over prompts. Divide the squared Frobenius norm of the projection by ‖X‖². The separate one-hot a and b spans jointly have centered rank 14. Adding one-hot k raises the rank to 20, since linear k is already additive. U is the joint fraction minus the operand fraction. The constant lookup has no variance and uses U = 0 by convention. A positive change in a fraction can also reflect loss of other variance. The step comparison localizes changes in U and does not identify an individual neuron or an independent computation.

At zero-based layer l of L, y is post-attention and h is post-MLP. Subtract previous h from y in U units, then y from h. The Exit change includes final normalization and H's product-key memory. Birth here means largest positive single step before Exit. The table also gives the first U ≥ .10 to separate onset from maximum change. Attention and MLP columns sum signed changes over all calls. The appendix reports every live step.


| Model | Site | Largest attention Δ | Largest MLP Δ | Birth l/L | First ≥.10 | Σ attn | Σ MLP | Peak before Exit | Exit Δ | Exit U | Exit cos | NL cos |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Q | equals | y14 +0.01235 | h11 +0.02027 | 11/24 = 0.4583 | — | 0.01719 | 0.01990 | h14 0.07115 | -0.00336 | 0.03374 | 0.12825 | -0.02013 |
| Q | live | y14 +0.04054 | h20 +0.04791 | 20/24 = 0.8333 | h20 | 0.03330 | 0.09211 | y23 0.15734 | -0.00923 | 0.11619 | 0.18081 | 0.23676 |
| B | equals | y6 +0.02862 | h23 +0.04386 | 23/28 = 0.8214 | h9 | -0.04169 | 0.18413 | h26 0.15760 | 0.01082 | 0.15327 | 0.14843 | 0.27417 |
| B | live | y6 +0.02403 | h23 +0.20107 | 23/28 = 0.8214 | h18 | 0.03104 | 0.26823 | y27 0.35526 | 0.00040 | 0.29967 | 0.38144 | 0.49207 |
| I | equals | y6 +0.02520 | h23 +0.04324 | 23/28 = 0.8214 | h11 | -0.03456 | 0.17000 | h19 0.14996 | 0.00170 | 0.13714 | 0.13724 | 0.31919 |
| I | live | y6 +0.02320 | h23 +0.21156 | 23/28 = 0.8214 | h19 | 0.02709 | 0.28892 | y27 0.36998 | 0.00166 | 0.31767 | 0.42905 | 0.49440 |
| S | equals | y0 +0.03999 | h0 +0.01357 | 0/32 = 0.0000 | — | 0.01631 | 0.00725 | h0 0.05356 | -0.00167 | 0.02189 | 0.20516 | 0.05836 |
| S | live | y8 +0.00839 | h28 +0.00397 | 8/32 = 0.2500 | — | 0.02600 | -0.00818 | y21 0.04728 | -0.00061 | 0.01722 | 0.14393 | 0.24325 |
| H | live | y0 +0.00201 | h4 +0.00012 | 0/12 = 0.0000 | — | 0.00266 | 0.00050 | y6 0.00360 | 0.00009 | 0.00324 | 0.06226 | -0.00659 |

**The decisive step is h23, at 23/28 = 0.82143 depth.** From y23 to h23, U rises from .09371 to .29478 in B and .10122 to .31278 in I. The immediately preceding attention changes are −.00216 and −.00262. The vocabulary lens goes from 9 and 10 ADD hits to 36 each, and from one SUB hit to seven each. The last block then reduces U after the y27 peak. Attention may deliver the inputs to these MLPs. The decomposition by step cannot apportion credit for that upstream work.

At the preceding equals position, the immediate bare-digit vocabulary lens gets zero arithmetic answers at Exit on all four models. That position also has its largest U increase at h23 in B and I. Its Exit U is only .15327 and .13714. In particular, the same-layer h23 equals state cannot have supplied the space's h23 jump through attention. That layer's attention has already run. Earlier equals states and later reads remain possible.

For alignment take seven equally weighted ADD centroids at k = 2…8 and the seven SUB states, center each cloud separately and take their Frobenius cosine. No rotation is fitted. The nonlinear comparison uses ADD residuals R = (I − P₁,a,b)X and a SUB contrast defined below. R is orthogonal in sample space to the operand columns. Its feature vectors need not be perpendicular to every operand direction in hidden space.

### Held-out orders and transfer

The 20 folds hold out one unordered pair and both of its orders together. Fit centered one-hot least squares by pseudoinverse on training rows alone. Apply the same intercept and coefficients to test rows. An unseen operand level gets zero centered coefficient. Fit class centroids on training states or on their training residuals. Rank by dot product with unit prototype directions after subtracting the training mean from prototypes and queries. This is cosine ranking for a nonzero query. Choose the lowest label on ties. Rank is one plus the number strictly higher.

Sums 2 and 3 each have a single unordered realization. Their three test rows always miss and rank eighth. The ceiling is 33/36. Correlation is Pearson r of the predicted top digit with k, undefined for a constant prediction. All folds reuse other operands and the test distribution is triangular. The result tests order leakage and interpolation, with no claim of new-digit extrapolation.


| Model | Feature | Exit /36 | Supported /33 | Mean rank | r | Best /36 | At U peak /36 |
|---|---|---|---|---|---|---|---|
| Q | full | 5 | 15.1515% | 4.63889 | 0.54718 | h21 9 | 9 |
| Q | nl | 21 | 63.6364% | 2.41667 | 0.38632 | h21 25 | 24 |
| B | full | 20 | 60.6061% | 2.19444 | 0.56344 | h26 28 | 28 |
| B | nl | 30 | 90.9091% | 1.72222 | 0.64288 | h26 33 | 33 |
| I | full | 24 | 72.7273% | 2.11111 | 0.79457 | h26 28 | 28 |
| I | nl | 30 | 90.9091% | 1.72222 | 0.64288 | h24 33 | 33 |
| S | full | 0 | 0.0000% | 6.30556 | 0.45930 | y4 1 | 0 |
| S | nl | 5 | 15.1515% | 4.22222 | -0.02932 | h29 7 | 1 |
| H | full | 0 | 0.0000% | 6.61111 | 0.45590 | y0 0 | 0 |
| H | nl | 3 | 9.0909% | 4.75000 | 0.33356 | h10 4 | 1 |

B and I make identical Exit residual predictions. Both miss all three unsupported rows, two rows at sum 4 and one at sum 5. Every ordered pair at sums 6–9 is correct. This yields 30/33 where the class is available. The identical errors and r = .643 matter despite the high hit rate. Label order and magnitude distance are separate properties.

The seven SUB rows have seven distinct first operands. Their own categorical projection has rank seven with intercept, giving identically zero residual and undefined residual cosine. Fitting it and decoding round-off would invalidate the test. I therefore separate four estimands.

- **full** uses the original states in both panels.
- **nl_raw** uses the exact 36-row ADD projection residual against untouched SUB. This tests whether the ADD residual decoder alone transfers.
- **nl** uses that ADD residual and, for SUB, the fixed contrast M(a,b) = X(a,b) − X(a,0) − X(0,b) + X(0,0) with the same operator. This is also the NL cosine convention.
- **mixed** uses M on both sides. Every additive surface cancels algebraically. The zero anchors are disjoint from scored prompts, require no fitting or answer labels, and can introduce their own interactions. The 0−1 prompt in particular has a negative result. This is a sensitivity test, not an estimate of a literal seven-row orthogonal residual.

ADD→SUB fits on 36 additions. The training mean uses all 36, then only prototypes 2–8 compete. SUB→ADD trains on seven rows and scores all 28 ordered pairs at k = 2…8. No target mean alignment or decoder refit. For reverse nl and nl_raw the fixed ADD projection mixes unlabeled target rows including k = 9, so those are transductive feature diagnostics. Reverse full and mixed are strictly pointwise at evaluation. Chance is 1/7 for all four.

Permute source class names jointly within each digit, 500 uniform draws with replacement shared across steps. This is equivalent to relabeling the seven fixed prototypes. It preserves both pair orders and avoids a spurious 28-independent-trials test. p = (1 + number at least as accurate)/501. The max-depth column compares the best observed count with the maximum over y, h and Exit in each draw, separately per model, direction, site and feature. It does not adjust across those families. Best ties use the earliest step. A dash means no threshold crossing. The first-five column applies to ADD→SUB only.


| Model | Feature | First ≥5 | AS best /7 | p | p max-depth | AS Exit | SA best /28 | p | p max-depth | SA Exit |
|---|---|---|---|---|---|---|---|---|---|---|
| Q | full | — | Exit 4 | 0.01796 | 0.05788 | 4 | h20 7 | 0.08583 | 0.69062 | 4 |
| Q | nl_raw | — | h21 3 | 0.03792 | 0.16766 | 1 | h20 12 | 0.00200 | 0.07784 | 9 |
| Q | nl | — | h20 4 | 0.00798 | 0.02994 | 3 | y21 11 | 0.02196 | 0.14970 | 8 |
| Q | mixed | — | h21 4 | 0.01597 | 0.09381 | 4 | y22 8 | 0.07385 | 0.37725 | 6 |
| B | full | h23 | h23 6 | 0.00200 | 0.00200 | 4 | h26 24 | 0.00200 | 0.00200 | 16 |
| B | nl_raw | h23 | h23 6 | 0.00200 | 0.00200 | 1 | h25 24 | 0.00200 | 0.00200 | 7 |
| B | nl | h24 | y27 6 | 0.00200 | 0.00200 | 6 | h26 24 | 0.00200 | 0.00200 | 16 |
| B | mixed | h24 | h25 6 | 0.00200 | 0.00200 | 6 | h26 11 | 0.01397 | 0.03393 | 10 |
| I | full | h23 | h23 6 | 0.00200 | 0.00200 | 5 | h26 26 | 0.00200 | 0.00200 | 19 |
| I | nl_raw | h23 | h23 6 | 0.00200 | 0.00200 | 5 | h25 26 | 0.00200 | 0.00200 | 9 |
| I | nl | h23 | h26 6 | 0.00200 | 0.00200 | 6 | h26 24 | 0.00200 | 0.00200 | 17 |
| I | mixed | h24 | h25 6 | 0.00200 | 0.00200 | 6 | Exit 13 | 0.01198 | 0.01597 | 13 |
| S | full | — | y8 2 | 0.23353 | 0.81836 | 0 | h1 3 | 0.82834 | 1.00000 | 3 |
| S | nl_raw | — | y12 2 | 0.24152 | 0.74651 | 1 | y2 7 | 0.13373 | 1.00000 | 6 |
| S | nl | — | Exit 3 | 0.03992 | 0.40719 | 3 | Exit 10 | 0.04990 | 0.13174 | 10 |
| S | mixed | — | h8 2 | 0.22355 | 0.98403 | 2 | Exit 9 | 0.02395 | 0.22355 | 9 |
| H | full | — | y0 1 | 1.00000 | 1.00000 | 1 | h11 5 | 0.34132 | 0.84431 | 5 |
| H | nl_raw | — | y0 1 | 1.00000 | 1.00000 | 1 | y0 7 | 0.13373 | 0.37725 | 1 |
| H | nl | — | y1 2 | 0.24152 | 0.86427 | 1 | y0 3 | 0.72255 | 0.72255 | 3 |
| H | mixed | — | y0 1 | 0.83633 | 1.00000 | 1 | y0 4 | 0.62475 | 0.92814 | 3 |

**The transfer jump is abrupt and imperfect.** In B and I at y23 the full decoder scores 0/7 and nl_raw scores 1/7. At h23 both score 6/7 with max-depth p = 1/501. The nl_raw predictions in order are 8, 3, 4, 5, 6, 7, 8. The extreme 2→8 error leaves r = .3953. No step reaches 7/7. For nl, the five-hit threshold moves to h24 in B and stays at h23 in I. For mixed it moves to h24 in both. Reverse full peaks at 24/28 and 26/28. Reverse mixed drops to 11/28 and 13/28, still above its permutation controls. No Q, S or H forward variant reaches five.

At Exit the nl_raw decoder has fallen to 1/7 in B and 5/7 in I while nl scores 6/7 in both. A geometry peak, a decoder optimum and an intervention optimum can occur at different steps. Operator offsets and the residual definition matter.

## T3 · Does a donor change the live answer?

At the live position add the unit-gain target-minus-source prototype difference. Full prototypes average centered ADD states. NL prototypes average the 36-row operand residual R. Global centering cancels in the difference. Each source has all six other targets. The wrong donor cycles to the next digit skipping the source, a derangement of the six alternatives. It reuses the exact corresponding donor forward while scoring the originally intended target. The Gaussian control is projected off all six donor contrasts and rescaled per pair. These controls match the donor norm per pair for orthogonal edits and as a set per source for wrong donors.

Probe post-MLP calls nearest .25L, .55L and .80L, plus the largest h jump, largest h value and exact all-step birth and peak, deduplicated. A y edit runs the same layer's MLP. All subsequent blocks receive the edited self keys and values and unchanged causal prefix keys and values. Apply the actual Exit and whole vocabulary head. The unchanged replay check above measures numerical drift.

Each triple below is **donor / matched orthogonal / wrong donor**. Hits are greedy target outputs out of 42. The margin is Δ ln P(target) − Δ ln P(source). Specificity subtracts the mean change for the five other eligible wrong digits from the target change. Both use natural logs and the unedited prompt as reference. Target alone gives mean Δ ln P(target). All six targets per source share one baseline. The JSON also distinguishes newly acquired hits and hits starting from a correct source.


| Q step | Vector | Hits | Target | Margin | Specificity |
|---|---|---|---|---|---|
| h6 | full | 0/0/0 | +0.0008 / +0.0001 / +0.0066 | +0.0006 / +0.0013 / +0.0063 | +0.0037 / +0.0011 / +0.0106 |
| h6 | nl | 0/0/0 | +0.0005 / +0.0013 / +0.0005 | -0.0002 / +0.0016 / -0.0002 | -0.0006 / +0.0009 / -0.0006 |
| h13 | full | 0/0/0 | +0.0102 / -0.0072 / +0.0141 | +0.0343 / -0.0156 / +0.0382 | +0.0152 / -0.0072 / +0.0199 |
| h13 | nl | 0/0/0 | +0.0002 / -0.0025 / +0.0051 | -0.0020 / -0.0011 / +0.0029 | -0.0003 / -0.0020 / +0.0056 |
| h19 | full | 5/0/0 | +0.3045 / -0.0113 / -0.0475 | +0.9994 / +0.0323 / +0.6474 | +0.4766 / -0.0240 / +0.0543 |
| h19 | nl | 4/0/1 | +0.3178 / +0.0053 / -0.0039 | +0.7238 / +0.0430 / +0.4022 | +0.3409 / +0.0096 / -0.0451 |
| h20 | full | 23/0/0 | +1.1870 / -0.0253 / -0.1523 | +2.5768 / +0.0033 / +1.2375 | +1.4739 / -0.0019 / -0.1333 |
| h20 | nl | 11/0/0 | +0.8004 / -0.0090 / -0.0346 | +1.6462 / +0.0061 / +0.8112 | +0.8836 / -0.0073 / -0.1184 |
| h22 | full | 28/1/0 | +1.3325 / -0.0022 / -0.2022 | +3.3277 / +0.0046 / +1.7930 | +1.5423 / +0.0237 / -0.2994 |
| h22 | nl | 17/0/0 | +1.0905 / +0.0204 / -0.1827 | +2.5937 / +0.0376 / +1.3205 | +1.2055 / +0.0360 / -0.3224 |
| y23 | full | 28/0/0 | +1.3356 / +0.0289 / -0.1962 | +3.3244 / +0.0310 / +1.7927 | +1.5389 / +0.0399 / -0.2992 |
| y23 | nl | 18/0/0 | +1.0925 / +0.0155 / -0.1798 | +2.5968 / +0.0480 / +1.3245 | +1.2048 / +0.0092 / -0.3220 |

| B step | Vector | Hits | Target | Margin | Specificity |
|---|---|---|---|---|---|
| h7 | full | 0/0/0 | -0.0018 / +0.0028 / -0.0042 | -0.0053 / +0.0030 / -0.0076 | +0.0026 / +0.0041 / -0.0002 |
| h7 | nl | 0/0/0 | -0.0024 / +0.0007 / -0.0023 | -0.0017 / +0.0023 / -0.0016 | -0.0003 / -0.0004 / -0.0002 |
| h15 | full | 0/0/0 | +0.0028 / +0.0078 / -0.0007 | +0.0089 / +0.0286 / +0.0054 | +0.0068 / -0.0095 / +0.0026 |
| h15 | nl | 0/0/0 | +0.0047 / -0.0038 / +0.0032 | +0.0052 / -0.0045 / +0.0038 | +0.0023 / -0.0018 / +0.0005 |
| h22 | full | 5/0/1 | +0.4384 / +0.0208 / +0.0604 | +1.2278 / +0.0850 / +0.8497 | +0.3297 / -0.0044 / -0.1240 |
| h22 | nl | 1/0/1 | +0.3521 / -0.0049 / +0.0821 | +0.6503 / +0.0133 / +0.3803 | +0.2556 / -0.0192 / -0.0685 |
| h23 | full | 36/1/0 | +1.7952 / +0.0479 / +0.1720 | +3.6737 / +0.1776 / +2.0506 | +1.7814 / -0.0042 / -0.1665 |
| h23 | nl | 26/0/0 | +1.3640 / +0.0142 / +0.3286 | +2.6685 / +0.0427 / +1.6331 | +1.1818 / +0.0116 / -0.0607 |
| h26 | full | 42/0/0 | +2.0715 / -0.0868 / -0.1855 | +4.1972 / -0.1175 / +1.9402 | +2.1399 / -0.0205 / -0.5685 |
| h26 | nl | 38/0/0 | +1.8137 / +0.0022 / +0.0080 | +3.4228 / -0.0476 / +1.6171 | +1.8071 / +0.0676 / -0.3598 |
| y27 | full | 42/0/0 | +2.0738 / -0.0695 / -0.1925 | +4.2062 / -0.1145 / +1.9398 | +2.1496 / +0.0079 / -0.5700 |
| y27 | nl | 38/0/0 | +1.8146 / -0.0532 / +0.0019 | +3.4266 / -0.0926 / +1.6140 | +1.8112 / -0.0056 / -0.3640 |

| I step | Vector | Hits | Target | Margin | Specificity |
|---|---|---|---|---|---|
| h7 | full | 0/0/0 | -0.0047 / -0.0032 / -0.0074 | -0.0068 / -0.0033 / -0.0096 | +0.0025 / -0.0051 / -0.0008 |
| h7 | nl | 0/0/0 | -0.0022 / -0.0002 / -0.0027 | -0.0008 / -0.0005 / -0.0013 | +0.0001 / +0.0008 / -0.0005 |
| h15 | full | 0/0/0 | +0.0038 / +0.0200 / +0.0019 | +0.0060 / +0.0387 / +0.0040 | +0.0042 / +0.0053 / +0.0019 |
| h15 | nl | 0/0/0 | +0.0076 / -0.0077 / +0.0075 | +0.0090 / -0.0077 / +0.0089 | +0.0013 / -0.0036 / +0.0012 |
| h22 | full | 4/0/1 | +0.5756 / -0.0354 / +0.1559 | +1.3309 / +0.0098 / +0.9112 | +0.3765 / -0.0659 / -0.1272 |
| h22 | nl | 1/0/0 | +0.4394 / +0.0050 / +0.1493 | +0.7454 / +0.0182 / +0.4553 | +0.2835 / +0.0021 / -0.0646 |
| h23 | full | 38/0/0 | +2.1303 / +0.0043 / +0.2398 | +4.1485 / +0.0392 / +2.2581 | +2.0561 / +0.0207 / -0.2124 |
| h23 | nl | 23/0/1 | +1.6149 / -0.0089 / +0.4375 | +2.9127 / +0.0437 / +1.7352 | +1.3246 / -0.0289 / -0.0883 |
| h26 | full | 42/0/0 | +2.4254 / -0.0575 / -0.1774 | +4.7781 / -0.0857 / +2.1754 | +2.4748 / +0.0000 / -0.6485 |
| h26 | nl | 40/0/0 | +2.1578 / -0.0009 / +0.0591 | +3.9057 / -0.0457 / +1.8070 | +2.1006 / +0.0527 / -0.4179 |
| y27 | full | 42/0/0 | +2.4280 / -0.0547 / -0.1910 | +4.7916 / -0.1013 / +2.1726 | +2.4867 / +0.0276 / -0.6560 |
| y27 | nl | 40/0/0 | +2.1594 / -0.1002 / +0.0516 | +3.9122 / -0.1619 / +1.8045 | +2.1055 / -0.0239 / -0.4238 |

| S step | Vector | Hits | Target | Margin | Specificity |
|---|---|---|---|---|---|
| y8 | full | 0/0/0 | -0.0005 / -0.0007 / +0.0009 | -0.0005 / -0.0002 / +0.0009 | +0.0002 / +0.0001 / +0.0018 |
| y8 | nl | 0/0/0 | -0.0003 / -0.0002 / -0.0002 | -0.0009 / -0.0002 / -0.0008 | -0.0005 / -0.0001 / -0.0003 |
| h8 | full | 0/0/0 | -0.0000 / +0.0000 / +0.0015 | -0.0006 / -0.0014 / +0.0009 | +0.0001 / -0.0009 / +0.0019 |
| h8 | nl | 0/0/0 | -0.0004 / +0.0001 / -0.0001 | -0.0010 / +0.0004 / -0.0007 | -0.0005 / +0.0001 / -0.0002 |
| h18 | full | 0/0/0 | +0.0075 / -0.0025 / -0.0017 | +0.0194 / -0.0004 / +0.0101 | +0.0077 / -0.0001 / -0.0033 |
| h18 | nl | 0/0/0 | +0.0056 / -0.0009 / -0.0031 | +0.0119 / -0.0018 / +0.0032 | +0.0048 / -0.0005 / -0.0056 |
| y21 | full | 0/0/0 | +0.0237 / -0.0000 / -0.0042 | +0.0561 / -0.0025 / +0.0283 | +0.0279 / +0.0004 / -0.0055 |
| y21 | nl | 0/0/0 | +0.0115 / +0.0010 / -0.0116 | +0.0245 / +0.0021 / +0.0014 | +0.0148 / -0.0016 / -0.0129 |
| h21 | full | 0/0/0 | +0.0248 / -0.0004 / +0.0029 | +0.0490 / +0.0043 / +0.0271 | +0.0229 / +0.0026 / -0.0033 |
| h21 | nl | 0/0/0 | +0.0126 / +0.0016 / -0.0097 | +0.0230 / +0.0018 / +0.0008 | +0.0145 / +0.0028 / -0.0121 |
| h26 | full | 4/0/0 | +0.1870 / -0.0391 / -0.1620 | +0.5336 / -0.0196 / +0.1845 | +0.3691 / -0.0342 / -0.0497 |
| h26 | nl | 0/0/0 | +0.0883 / +0.0021 / -0.0178 | +0.1739 / +0.0005 / +0.0678 | +0.0925 / +0.0037 / -0.0348 |
| h28 | full | 8/0/0 | +0.4303 / -0.0068 / -0.0907 | +0.8949 / -0.0243 / +0.3738 | +0.5118 / -0.0036 / -0.1135 |
| h28 | nl | 1/0/0 | +0.2212 / +0.0016 / -0.0237 | +0.4379 / +0.0044 / +0.1930 | +0.2366 / +0.0039 / -0.0572 |

| H step | Vector | Hits | Target | Margin | Specificity |
|---|---|---|---|---|---|
| y0 | full | 0/0/0 | +0.0325 / +0.0006 / +0.0243 | +0.0648 / +0.0010 / +0.0565 | +0.0327 / +0.0015 / +0.0228 |
| y0 | nl | 0/0/0 | -0.0026 / -0.0013 / -0.0007 | -0.0046 / -0.0011 / -0.0028 | -0.0024 / -0.0013 / -0.0002 |
| h0 | full | 0/0/0 | +0.0328 / -0.0003 / +0.0227 | +0.0656 / -0.0025 / +0.0555 | +0.0335 / -0.0011 / +0.0213 |
| h0 | nl | 0/0/0 | -0.0023 / +0.0008 / -0.0006 | -0.0042 / +0.0006 / -0.0025 | -0.0022 / +0.0004 / -0.0001 |
| h3 | full | 0/0/0 | +0.0555 / -0.0011 / +0.0296 | +0.1101 / -0.0081 / +0.0843 | +0.0564 / +0.0012 / +0.0254 |
| h3 | nl | 0/0/0 | +0.0010 / +0.0011 / -0.0006 | +0.0023 / +0.0015 / +0.0008 | +0.0013 / +0.0001 / -0.0006 |
| h4 | full | 0/0/0 | +0.0763 / +0.0017 / +0.0438 | +0.1528 / +0.0027 / +0.1203 | +0.0764 / +0.0003 / +0.0374 |
| h4 | nl | 0/0/0 | -0.0006 / -0.0015 / -0.0003 | -0.0007 / -0.0024 / -0.0004 | -0.0005 / -0.0020 / -0.0002 |
| h5 | full | 0/0/0 | +0.0866 / -0.0051 / +0.0511 | +0.1716 / -0.0129 / +0.1361 | +0.0855 / -0.0017 / +0.0429 |
| h5 | nl | 0/0/0 | -0.0001 / -0.0013 / +0.0001 | +0.0003 / -0.0008 / +0.0005 | -0.0000 / -0.0010 / +0.0003 |
| y6 | full | 0/0/0 | +0.0954 / +0.0040 / +0.0602 | +0.1907 / +0.0019 / +0.1555 | +0.0946 / +0.0024 / +0.0524 |
| y6 | nl | 0/0/0 | -0.0001 / +0.0012 / +0.0010 | +0.0004 / +0.0005 / +0.0014 | +0.0000 / -0.0000 / +0.0013 |
| h7 | full | 0/0/0 | +0.0900 / -0.0070 / +0.0644 | +0.1835 / -0.0066 / +0.1579 | +0.0909 / -0.0170 / +0.0602 |
| h7 | nl | 0/0/0 | +0.0007 / -0.0024 / +0.0000 | +0.0022 / -0.0036 / +0.0015 | +0.0008 / -0.0023 / -0.0000 |
| h10 | full | 0/0/0 | +0.1266 / -0.0013 / +0.0859 | +0.2746 / -0.0039 / +0.2338 | +0.1360 / +0.0078 / +0.0870 |
| h10 | nl | 0/0/0 | -0.0039 / -0.0021 / -0.0018 | -0.0066 / -0.0036 / -0.0045 | -0.0035 / -0.0014 / -0.0010 |

**The nonlinear contrast works late.** In B and I, h7 and h15 produce no NL hits, h22 produces one each, and h23 yields 26 and 23. At y27 the fractions are 90.48% and 95.24%. The mean margin shifts are +3.427 and +3.912 nats. Specificity is +1.811 and +2.105 nats. Every one of these B/I hits starts from the correct source. Both full donors reach 42/42. The NL result is already present at h26, before the last block, with 38 and 40 hits.

At Q's y23 peak only six transfers start from a correct source. Five of those hit the intended target, out of 18 target hits overall. S reaches one NL hit at h28 and H has none. Neither has correct native SUB answers. Counting those interventions as flips away from a correct answer would be misleading. The unit gain does not equalize full and NL vector lengths. Each comparison to orthogonal noise uses its own length.

### Live cancellation surgery

At each layer and selected prefix, x enters attention, a is its residual update, f includes the MLP pre-norm, y = x+a and h = y+f(y). Use g = ⟨f(y)−f(x),a⟩/‖a‖². Replace h with h−q for q = min(0,g)a. Each subsequent g uses the evolving deletion branch. The paired control subtracts a seeded random vector perpendicular to the control branch's own local a, with length ‖q‖ from the paired deletion branch at the identical prefix and layer. The same prefix noise is shared across scopes before reprojection.

Only unmodified upstream prefixes are shared. The equals-only branch recomputes the downstream space through each later attention call. Prefix-only includes all tokens before the equals token, including the operator and format tokens. All-position edits include every causal position. H has a single final equals position. Changes below are relative to native. LP pairs are Δ ln P over vocabulary / ten digits. Counts use full-vocabulary greedy outputs.


| Model | Scope | Edit | ADD/SUB | ADD ΔLP | SUB ΔLP | Exit U | ΔU | Cos | Δcos |
|---|---|---|---|---|---|---|---|---|---|
| Q | final_pos_only | cancel_off | 20/3 | +0.12953 / +0.12973 | +0.09477 / +0.09547 | 0.11711 | 0.00093 | 0.22596 | 0.04515 |
| Q | final_pos_only | matched_orth | 15/1 | -0.11982 / -0.11983 | -0.01236 / -0.01144 | 0.11047 | -0.00571 | 0.03165 | -0.14916 |
| Q | equals_pos_only | cancel_off | 19/1 | +0.00498 / +0.00506 | -0.07328 / -0.07348 | 0.11388 | -0.00230 | 0.18900 | 0.00819 |
| Q | equals_pos_only | matched_orth | 18/1 | -0.03423 / -0.03413 | -0.05302 / -0.05255 | 0.11944 | 0.00325 | 0.17893 | -0.00188 |
| Q | prefix_only | cancel_off | 14/4 | -0.09797 / -0.09803 | +0.45578 / +0.45569 | 0.11695 | 0.00077 | 0.16281 | -0.01799 |
| Q | prefix_only | matched_orth | 17/1 | -0.14778 / -0.14770 | -0.15282 / -0.15288 | 0.10588 | -0.01030 | 0.10065 | -0.08016 |
| Q | all_positions | cancel_off | 18/4 | +0.05227 / +0.05243 | +0.45986 / +0.45991 | 0.12070 | 0.00451 | 0.22825 | 0.04744 |
| Q | all_positions | matched_orth | 12/0 | -0.30282 / -0.30266 | -0.21642 / -0.21462 | 0.10292 | -0.01327 | 0.01496 | -0.16585 |
| B | final_pos_only | cancel_off | 33/7 | +0.07941 / +0.07955 | +0.20385 / +0.20395 | 0.28676 | -0.01290 | 0.40436 | 0.02292 |
| B | final_pos_only | matched_orth | 31/7 | -0.03898 / -0.03846 | +0.02745 / +0.02747 | 0.27646 | -0.02320 | 0.39601 | 0.01457 |
| B | equals_pos_only | cancel_off | 32/7 | -0.05474 / -0.05462 | -0.02619 / -0.02619 | 0.28153 | -0.01814 | 0.35774 | -0.02370 |
| B | equals_pos_only | matched_orth | 34/7 | -0.07340 / -0.07328 | -0.04929 / -0.04928 | 0.27924 | -0.02042 | 0.30321 | -0.07823 |
| B | prefix_only | cancel_off | 21/7 | -0.44645 / -0.44570 | -0.37965 / -0.37953 | 0.23691 | -0.06276 | 0.28196 | -0.09947 |
| B | prefix_only | matched_orth | 30/7 | -0.10300 / -0.10294 | +0.00311 / +0.00314 | 0.25933 | -0.04034 | 0.42004 | 0.03860 |
| B | all_positions | cancel_off | 19/5 | -0.53028 / -0.52954 | -0.64276 / -0.64232 | 0.21632 | -0.08335 | 0.16469 | -0.21675 |
| B | all_positions | matched_orth | 24/7 | -0.28201 / -0.28127 | -0.07818 / -0.07806 | 0.22773 | -0.07194 | 0.31022 | -0.07122 |
| I | final_pos_only | cancel_off | 35/7 | +0.01638 / +0.01609 | +0.14787 / +0.14798 | 0.30665 | -0.01102 | 0.40947 | -0.01958 |
| I | final_pos_only | matched_orth | 32/7 | -0.14781 / -0.14754 | -0.08433 / -0.08428 | 0.26619 | -0.05148 | 0.31461 | -0.11444 |
| I | equals_pos_only | cancel_off | 33/7 | -0.08891 / -0.08881 | -0.04383 / -0.04383 | 0.29710 | -0.02057 | 0.41844 | -0.01062 |
| I | equals_pos_only | matched_orth | 34/7 | -0.01757 / -0.01762 | +0.00209 / +0.00213 | 0.29789 | -0.01978 | 0.38641 | -0.04264 |
| I | prefix_only | cancel_off | 26/7 | -0.44389 / -0.44246 | -0.29740 / -0.29725 | 0.25181 | -0.06586 | 0.34984 | -0.07921 |
| I | prefix_only | matched_orth | 35/7 | -0.09062 / -0.09052 | -0.05598 / -0.05598 | 0.27768 | -0.03998 | 0.36059 | -0.06847 |
| I | all_positions | cancel_off | 17/5 | -0.64477 / -0.64472 | -0.63673 / -0.63639 | 0.22876 | -0.08891 | 0.21075 | -0.21830 |
| I | all_positions | matched_orth | 29/7 | -0.28105 / -0.28075 | -0.23368 / -0.23354 | 0.21073 | -0.10694 | 0.28820 | -0.14085 |
| S | final_pos_only | cancel_off | 3/0 | -0.01582 / -0.01559 | -0.05801 / -0.05805 | 0.01532 | -0.00189 | 0.10781 | -0.03612 |
| S | final_pos_only | matched_orth | 3/0 | -0.01140 / -0.01131 | +0.01550 / +0.01548 | 0.03582 | 0.01860 | 0.17181 | 0.02789 |
| S | equals_pos_only | cancel_off | 3/0 | +0.00700 / +0.00690 | -0.01804 / -0.01831 | 0.01723 | 0.00001 | 0.13662 | -0.00731 |
| S | equals_pos_only | matched_orth | 3/0 | +0.00931 / +0.00930 | -0.00640 / -0.00644 | 0.02216 | 0.00494 | 0.07482 | -0.06911 |
| S | prefix_only | cancel_off | 1/0 | -0.02226 / -0.02275 | +0.17759 / +0.17719 | 0.02508 | 0.00787 | 0.18031 | 0.03638 |
| S | prefix_only | matched_orth | 2/0 | -0.21634 / -0.21588 | -0.13233 / -0.13160 | 0.02230 | 0.00508 | -0.11830 | -0.26222 |
| S | all_positions | cancel_off | 1/0 | -0.15904 / -0.15941 | -0.07180 / -0.07209 | 0.01850 | 0.00128 | 0.19657 | 0.05264 |
| S | all_positions | matched_orth | 2/0 | -0.20760 / -0.20688 | -0.13987 / -0.13930 | 0.04381 | 0.02660 | -0.21235 | -0.35628 |
| H | final_pos_only | cancel_off | 0/0 | -0.00723 / +0.00129 | +0.00340 / +0.00561 | 0.00325 | 0.00001 | 0.06309 | 0.00083 |
| H | final_pos_only | matched_orth | 0/0 | -0.00112 / -0.00071 | +0.00079 / +0.00045 | 0.00410 | 0.00085 | 0.06538 | 0.00312 |
| H | prefix_only | cancel_off | 0/0 | +0.00297 / +0.00117 | -0.01315 / -0.01364 | 0.00318 | -0.00007 | 0.06012 | -0.00213 |
| H | prefix_only | matched_orth | 0/0 | +0.00064 / -0.00028 | +0.00134 / +0.00192 | 0.00333 | 0.00009 | 0.05888 | -0.00338 |
| H | all_positions | cancel_off | 0/0 | -0.00409 / +0.00248 | -0.00957 / -0.00777 | 0.00318 | -0.00006 | 0.06100 | -0.00126 |
| H | all_positions | matched_orth | 0/0 | -0.00051 / -0.00102 | +0.00202 / +0.00224 | 0.00420 | 0.00095 | 0.06198 | -0.00028 |

**Most of the loss can occur before the equals token.** Prefix-only deletion reduces B and I to 21 and 26 ADD hits, versus 30 and 35 for their paired controls. Equals-only leaves 32 and 33, final-only 33 and 35. The final-only edit even raises mean true-answer vocabulary log probability on both operators in both models. Across the full sequence ADD falls to 19 and 17 versus 24 and 29 in the controls. SUB falls from seven to five in both, versus seven for each control. These are interacting interventions. Subtracting their losses does not isolate a single operand.

All-position deletion reduces U to .2163 and .2288 and centered cosine to .1647 and .2107. There is substantial remaining structure. In I the orthogonal control leaves a **smaller** U (.2107) while getting **more** answers right (29). Thus the accuracy loss cannot be attributed to a monotone U collapse. Q even improves SUB to four hits under all-position deletion. These effects constrain the opposition hypothesis without establishing necessity at a particular token or for every model.


## T4 · SOP-27 certificate ledger

| Claim | T1 check | T2 swap | T3 evidence | T4 verdict |
|---|---|---|---|---|
| The main U jump is an MLP step for B and I | Same answer token, position and rows | y23 versus h23 | +.20107 and +.21156 with both lenses reaching 36/36 and 7/7 | CERTIFIED_BEDROCK for these traces |
| Reversed orders alone explain the residual decoder | 20 grouped splits | Train-only projection | B and I both get 30/36 | FALSE_BEDROCK_SUSPECT |
| One can estimate an independent SUB one-hot residual on these seven rows | Seven distinct minuends | Saturated projection | Zero residual by rank | FALSE_BEDROCK_SUSPECT |
| ADD residual structure can steer SUB outputs selectively | Frozen digits and unit gain | Orthogonal and wrong-target controls | 38 and 40 of 42 at y27, controls zero | CERTIFIED_BEDROCK for late causal sufficiency in B and I |
| The same intervention works throughout depth and across checkpoints | Same contrasts at early calls | S, H, Q and early B/I | Early zeros and weak negative controls | FALSE_BEDROCK_SUSPECT |
| Negative opposition only at the equals token is necessary for high live accuracy | Causal rerun through the space | Prefix and final scopes | B/I still 32 and 33 of 36 with equals-only removal | FALSE_BEDROCK_SUSPECT |
| Removal across positions impairs B/I more than this paired control | Same local edit lengths | Alternative direction | ADD losses 15/18 versus 10/6 | CERTIFIED_BEDROCK for greedy counts and this seed |
| A single abstract magnitude mediates ordinary computation | Seven shared answers, one SUB template | Relational prompts and mixed differences | Late output steering, no necessity or independent digit-code control | OPEN_BOUNDARY |

A late patch can directly bias an answer token. A causal change to the live answer establishes sufficiency for steering. Identifying a natural mediator would require showing necessity and rescue under changed answer codes, with multiple independent operand realizations of the same subtraction answer. The seven subtraction prompts confound k with the first operand. The prompts, target swaps and layers are dependent. B and I share ancestry. A single seeded direction per comparison cannot characterize the distribution of all random controls.

## Reproduction and audit

Run in `scratch/lpi206_ml_campaign` with the W8-A through W11-A scripts, references and pinned local weights intact. The script checks both W11-A result digests and both source digests, their cross-links, the five actual weight file contents, configs, tokenizers, tokenizer configs, and exact formatted continuations. The whitespace JSON links to the primary digest and supplies the token audit and numerical replay. It does not independently list weight hashes. The earlier dependency checks run through W11-A. Forward calculations use offline CPU FP32 with six Torch threads and deterministic algorithms. Statistical calculations use FP64. Seeds and all permutation assignments are saved. No training, network fetch or GPU idle requirement.

```bash
verify=$(mktemp -d)
set -eo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
guarded_python() {
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" "$@"
}
script=scripts/probe_w12a_nonlinear_sum_and_mediation.py
result=w12a_results.json
sha256sum "$script"
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  echo "$flags"
  time guarded_python $flags "$script"
  if [ "$flags" = "-I -B" ]; then cp "$result" "$verify/ref"; fi
  cmp "$verify/ref" "$result"
  sha256sum "$result"
done
wc -c "$result"
```


| Model | Checkpoint | Weight SHA-256 |
|---|---|---|
| Q | Qwen2.5-0.5B | `88c142557820ccad55bb59756bfcfcf891de9cc6202816bd346445188a0ed342` |
| B | Qwen2.5-1.5B | `a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796` |
| I | Qwen2.5-1.5B-Instruct | `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` |
| S | SmolLM2-360M | `7aaff6661428bed033abba9522bec81938678642cca3181fe752b6ca9e1e540f` |
| H | Hone-0-v2-600Cell-Muon-125M | `86e87d00da339c50bf94d214690f0bdeff06d6d18e14a5eac7709ac8cb1e7e73` |

Maximum relative norm error for patches 2.38e-07, maximum absolute cosine 8.94e-08.


Maximum relative norm error for surgery 3.01e-07, maximum absolute cosine 4.28e-08.


The separate audit recomputed greedy counts and conditional and vocabulary means, U increments, CV and transfer hits, permutation histograms and maximum-over-depth tails, and patch hits, margins and specificity from stored rows. See the receipt for R4. Tables round the underlying JSON.

Under `models.M`, use `audit` for token rows, `native` for scores, `trajectory.live.steps` and `trajectory.equals.steps` for geometry, lens, cv and cross. AS means ADD→SUB and SA means SUB→ADD. In `patches.steps` select step, vector and edit. Rows follow the top-level src, tgt and wrong arrays. Each delta_logp row covers digits 0–9. `surgery` is indexed by scope then edit. The stored prompts are stems before appending the audited gap IDs.

## Appendix · Live trajectory

Each layer has a y row followed by an h row. Lens entries give vocab/ten hits using the final RMS norm and tied head, with H memory only at actual Exit. CV is full/NL out of 36. AS gives full/nl_raw/nl out of seven. Residual cos is nl. The JSON contains the same measurements at the preceding equals token for Q, B, I and S with immediate bare-digit lens, plus all reverse ranks, permutation tails, relational lenses and mixed contrasts.


| Q step | Add R² | Joint R² | U | Step Δ | Cos | Residual cos | ADD lens | SUB lens | CV | AS |
|---|---|---|---|---|---|---|---|---|---|---|
| y0 | 0.99872 | 0.99939 | 0.00067 | 0.00067 | 0.07609 | 0.44351 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| h0 | 0.99828 | 0.99907 | 0.00079 | 0.00012 | 0.05365 | 0.09263 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| y1 | 0.99898 | 0.99951 | 0.00053 | -0.00026 | 0.02586 | -0.02189 | 0/6 | 0/1 | 0/2 | 1/1/2 |
| h1 | 0.99865 | 0.99939 | 0.00074 | 0.00020 | -0.06117 | 0.00556 | 0/6 | 0/1 | 0/1 | 1/1/1 |
| y2 | 0.99839 | 0.99924 | 0.00085 | 0.00011 | -0.03313 | 0.05160 | 0/6 | 0/1 | 0/1 | 1/1/1 |
| h2 | 0.99822 | 0.99916 | 0.00094 | 0.00009 | 0.00281 | 0.03323 | 0/0 | 0/0 | 0/0 | 1/1/1 |
| y3 | 0.95485 | 0.97054 | 0.01568 | 0.01475 | 0.02195 | 0.07371 | 0/0 | 0/0 | 0/5 | 1/1/2 |
| h3 | 0.95207 | 0.96914 | 0.01708 | 0.00139 | 0.03466 | 0.04676 | 0/0 | 0/0 | 0/5 | 1/0/2 |
| y4 | 0.91528 | 0.94541 | 0.03012 | 0.01305 | 0.05809 | 0.07042 | 0/2 | 0/0 | 0/3 | 1/1/1 |
| h4 | 0.91704 | 0.94690 | 0.02986 | -0.00026 | 0.09447 | 0.06743 | 0/0 | 0/0 | 0/3 | 0/1/2 |
| y5 | 0.90237 | 0.93879 | 0.03642 | 0.00656 | 0.09257 | 0.04695 | 0/0 | 0/0 | 0/5 | 0/1/2 |
| h5 | 0.90101 | 0.93616 | 0.03515 | -0.00127 | 0.12795 | 0.09083 | 0/1 | 0/0 | 1/5 | 1/1/1 |
| y6 | 0.90112 | 0.93836 | 0.03723 | 0.00208 | 0.09623 | 0.06603 | 0/5 | 0/0 | 0/6 | 0/1/1 |
| h6 | 0.90452 | 0.94166 | 0.03713 | -0.00010 | 0.14566 | 0.08781 | 0/0 | 0/0 | 0/5 | 0/1/1 |
| y7 | 0.92899 | 0.95774 | 0.02875 | -0.00838 | 0.11927 | 0.06523 | 0/0 | 0/0 | 0/5 | 0/1/1 |
| h7 | 0.93542 | 0.96283 | 0.02741 | -0.00134 | 0.08060 | 0.07099 | 0/0 | 0/0 | 0/6 | 0/2/1 |
| y8 | 0.94235 | 0.96688 | 0.02453 | -0.00288 | 0.03150 | 0.07432 | 0/0 | 0/0 | 0/5 | 0/1/1 |
| h8 | 0.94099 | 0.96636 | 0.02538 | 0.00085 | 0.01324 | 0.10217 | 0/6 | 0/0 | 0/6 | 0/1/1 |
| y9 | 0.93103 | 0.96023 | 0.02921 | 0.00383 | 0.00656 | 0.09650 | 0/7 | 0/1 | 0/6 | 1/1/2 |
| h9 | 0.92705 | 0.95810 | 0.03105 | 0.00184 | 0.02161 | 0.13119 | 0/0 | 0/0 | 0/7 | 0/1/3 |
| y10 | 0.91974 | 0.95467 | 0.03493 | 0.00388 | 0.00903 | 0.07687 | 0/6 | 0/0 | 0/3 | 0/1/1 |
| h10 | 0.91932 | 0.95427 | 0.03495 | 0.00002 | -0.02820 | 0.05438 | 0/6 | 0/0 | 0/3 | 1/1/1 |
| y11 | 0.91691 | 0.95301 | 0.03610 | 0.00115 | -0.04463 | 0.02634 | 0/8 | 0/0 | 0/2 | 1/1/1 |
| h11 | 0.90949 | 0.94770 | 0.03821 | 0.00211 | -0.01286 | 0.00795 | 0/0 | 0/0 | 0/5 | 1/1/1 |
| y12 | 0.90787 | 0.94739 | 0.03952 | 0.00131 | -0.02254 | 0.00107 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| h12 | 0.90931 | 0.94800 | 0.03868 | -0.00084 | -0.01976 | -0.01460 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| y13 | 0.90273 | 0.94460 | 0.04187 | 0.00319 | -0.00005 | -0.00108 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| h13 | 0.90857 | 0.94708 | 0.03851 | -0.00336 | 0.02824 | -0.02553 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| y14 | 0.83947 | 0.91852 | 0.07905 | 0.04054 | -0.01434 | 0.02507 | 0/0 | 0/0 | 0/3 | 0/1/1 |
| h14 | 0.82292 | 0.91318 | 0.09026 | 0.01120 | 0.01376 | 0.05731 | 0/0 | 0/0 | 1/1 | 0/1/1 |
| y15 | 0.83201 | 0.91730 | 0.08528 | -0.00497 | 0.04065 | 0.06135 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| h15 | 0.85435 | 0.93254 | 0.07819 | -0.00709 | 0.14310 | 0.14126 | 0/8 | 0/0 | 1/3 | 1/1/1 |
| y16 | 0.91062 | 0.95169 | 0.04107 | -0.03712 | -0.05530 | 0.12969 | 0/1 | 0/0 | 0/0 | 0/1/1 |
| h16 | 0.92489 | 0.96083 | 0.03594 | -0.00513 | -0.08494 | 0.17591 | 0/5 | 0/0 | 0/2 | 0/1/2 |
| y17 | 0.92443 | 0.96033 | 0.03590 | -0.00004 | -0.07917 | 0.17024 | 0/5 | 0/0 | 0/2 | 0/1/2 |
| h17 | 0.90586 | 0.95376 | 0.04790 | 0.01200 | 0.01554 | 0.28417 | 0/3 | 0/1 | 0/3 | 1/1/1 |
| y18 | 0.90875 | 0.95456 | 0.04581 | -0.00208 | 0.00995 | 0.27570 | 0/3 | 0/1 | 0/2 | 1/1/1 |
| h18 | 0.89106 | 0.94671 | 0.05564 | 0.00983 | 0.04158 | 0.32027 | 0/11 | 0/1 | 0/4 | 0/2/2 |
| y19 | 0.89271 | 0.94691 | 0.05420 | -0.00144 | 0.03566 | 0.30414 | 0/11 | 0/1 | 0/4 | 0/1/2 |
| h19 | 0.84422 | 0.92795 | 0.08373 | 0.02953 | 0.06005 | 0.30441 | 0/12 | 0/1 | 1/14 | 1/0/2 |
| y20 | 0.84716 | 0.92942 | 0.08226 | -0.00147 | 0.05677 | 0.30397 | 0/13 | 0/1 | 1/14 | 0/1/2 |
| h20 | 0.78365 | 0.91382 | 0.13017 | 0.04791 | 0.27028 | 0.39367 | 13/32 | 0/3 | 4/22 | 2/1/4 |
| y21 | 0.78107 | 0.91290 | 0.13183 | 0.00166 | 0.27184 | 0.39426 | 15/32 | 0/5 | 4/23 | 2/2/3 |
| h21 | 0.76091 | 0.90501 | 0.14410 | 0.01227 | 0.27888 | 0.35318 | 26/35 | 0/4 | 9/25 | 1/3/3 |
| y22 | 0.76271 | 0.90560 | 0.14289 | -0.00121 | 0.27021 | 0.35344 | 27/35 | 1/3 | 9/25 | 1/3/4 |
| h22 | 0.74092 | 0.89787 | 0.15696 | 0.01407 | 0.24105 | 0.34415 | 31/31 | 3/3 | 9/24 | 3/3/3 |
| y23 | 0.74030 | 0.89764 | 0.15734 | 0.00039 | 0.24491 | 0.34563 | 25/25 | 4/4 | 9/24 | 3/1/3 |
| h23 | 0.76904 | 0.89446 | 0.12541 | -0.03193 | 0.18333 | 0.27796 | 19/19 | 1/1 | 7/21 | 2/2/3 |
| Exit | 0.78286 | 0.89905 | 0.11619 | -0.00923 | 0.18081 | 0.23676 | 19/19 | 1/1 | 5/21 | 4/1/3 |

| B step | Add R² | Joint R² | U | Step Δ | Cos | Residual cos | ADD lens | SUB lens | CV | AS |
|---|---|---|---|---|---|---|---|---|---|---|
| y0 | 0.99999 | 1.00000 | 0.00001 | 0.00001 | -0.04446 | 0.02244 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| h0 | 0.99995 | 0.99998 | 0.00003 | 0.00002 | 0.01115 | 0.10643 | 0/5 | 0/1 | 0/0 | 1/1/1 |
| y1 | 0.97718 | 0.98656 | 0.00938 | 0.00935 | 0.09098 | 0.09020 | 0/3 | 0/1 | 0/1 | 1/1/1 |
| h1 | 0.98237 | 0.98960 | 0.00723 | -0.00216 | 0.12771 | 0.05568 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| y2 | 0.98524 | 0.99158 | 0.00634 | -0.00089 | 0.08317 | 0.07779 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| h2 | 0.98152 | 0.99049 | 0.00897 | 0.00263 | 0.04928 | 0.14665 | 0/3 | 0/0 | 0/3 | 1/1/0 |
| y3 | 0.98136 | 0.98990 | 0.00853 | -0.00043 | 0.04613 | 0.09604 | 0/1 | 0/1 | 0/3 | 1/1/0 |
| h3 | 0.98066 | 0.98925 | 0.00859 | 0.00006 | 0.13254 | 0.06708 | 0/0 | 0/0 | 0/1 | 0/1/1 |
| y4 | 0.98017 | 0.98819 | 0.00802 | -0.00057 | 0.13938 | 0.05955 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| h4 | 0.98047 | 0.98869 | 0.00823 | 0.00021 | 0.15652 | 0.02553 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| y5 | 0.95609 | 0.98027 | 0.02417 | 0.01595 | 0.16397 | -0.00297 | 0/1 | 0/1 | 0/4 | 1/1/2 |
| h5 | 0.95835 | 0.98117 | 0.02282 | -0.00135 | 0.24872 | 0.03119 | 0/0 | 0/1 | 0/3 | 1/1/1 |
| y6 | 0.90177 | 0.94863 | 0.04685 | 0.02403 | 0.18490 | -0.02496 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| h6 | 0.90041 | 0.95006 | 0.04965 | 0.00280 | 0.22426 | -0.01091 | 0/5 | 0/1 | 0/3 | 1/1/1 |
| y7 | 0.88279 | 0.94205 | 0.05926 | 0.00960 | 0.16482 | 0.02074 | 0/0 | 0/1 | 0/2 | 1/1/1 |
| h7 | 0.87517 | 0.93906 | 0.06390 | 0.00464 | 0.11558 | 0.05547 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| y8 | 0.86204 | 0.93103 | 0.06899 | 0.00510 | 0.08881 | 0.03901 | 0/0 | 0/1 | 0/1 | 1/1/1 |
| h8 | 0.85612 | 0.93102 | 0.07490 | 0.00591 | 0.14451 | 0.05653 | 0/5 | 0/1 | 0/1 | 1/1/1 |
| y9 | 0.86409 | 0.93446 | 0.07037 | -0.00453 | 0.11847 | 0.07454 | 0/5 | 0/1 | 0/1 | 1/1/2 |
| h9 | 0.87327 | 0.94065 | 0.06738 | -0.00298 | 0.09816 | 0.05672 | 0/0 | 0/1 | 1/1 | 1/1/2 |
| y10 | 0.86029 | 0.93339 | 0.07310 | 0.00572 | 0.07534 | 0.03425 | 0/3 | 0/1 | 1/1 | 2/1/1 |
| h10 | 0.87741 | 0.94567 | 0.06826 | -0.00484 | 0.16059 | 0.18439 | 0/1 | 0/1 | 1/1 | 1/1/1 |
| y11 | 0.87196 | 0.94247 | 0.07052 | 0.00226 | 0.16195 | 0.18395 | 0/3 | 0/1 | 1/1 | 1/1/1 |
| h11 | 0.87690 | 0.94251 | 0.06562 | -0.00490 | 0.22234 | 0.16375 | 0/2 | 0/1 | 1/1 | 1/1/0 |
| y12 | 0.87645 | 0.94303 | 0.06658 | 0.00096 | 0.22466 | 0.16422 | 0/1 | 0/0 | 1/1 | 0/1/0 |
| h12 | 0.86987 | 0.94008 | 0.07020 | 0.00363 | 0.22105 | 0.15026 | 0/3 | 0/1 | 1/2 | 1/1/1 |
| y13 | 0.85647 | 0.93339 | 0.07692 | 0.00672 | 0.19094 | 0.15123 | 0/3 | 0/1 | 1/2 | 1/1/1 |
| h13 | 0.85161 | 0.93021 | 0.07860 | 0.00168 | 0.16259 | 0.15649 | 0/2 | 0/1 | 1/3 | 1/1/2 |
| y14 | 0.85110 | 0.93013 | 0.07902 | 0.00043 | 0.16467 | 0.14521 | 0/2 | 0/1 | 1/3 | 1/1/3 |
| h14 | 0.84434 | 0.92944 | 0.08510 | 0.00608 | 0.15185 | 0.12569 | 0/2 | 0/1 | 0/3 | 1/1/2 |
| y15 | 0.83756 | 0.92579 | 0.08822 | 0.00312 | 0.15828 | 0.13982 | 0/2 | 0/1 | 0/3 | 1/1/1 |
| h15 | 0.84038 | 0.92681 | 0.08643 | -0.00179 | 0.17804 | 0.14303 | 0/3 | 0/1 | 0/4 | 1/1/1 |
| y16 | 0.82701 | 0.91918 | 0.09217 | 0.00573 | 0.16774 | 0.15489 | 0/2 | 0/1 | 0/2 | 1/1/2 |
| h16 | 0.82290 | 0.91654 | 0.09364 | 0.00147 | 0.14552 | 0.16329 | 0/1 | 0/2 | 0/3 | 1/1/2 |
| y17 | 0.82152 | 0.91614 | 0.09462 | 0.00098 | 0.15383 | 0.16862 | 0/1 | 0/1 | 0/3 | 1/1/2 |
| h17 | 0.81985 | 0.91702 | 0.09717 | 0.00254 | 0.21029 | 0.20716 | 0/3 | 0/1 | 0/4 | 1/1/2 |
| y18 | 0.82152 | 0.91826 | 0.09674 | -0.00043 | 0.20132 | 0.19380 | 0/4 | 0/1 | 0/4 | 1/1/2 |
| h18 | 0.81740 | 0.91776 | 0.10036 | 0.00363 | 0.20715 | 0.19698 | 0/6 | 0/2 | 0/4 | 1/2/2 |
| y19 | 0.81589 | 0.91465 | 0.09877 | -0.00160 | 0.21029 | 0.19948 | 0/3 | 0/1 | 0/4 | 1/1/2 |
| h19 | 0.80601 | 0.90881 | 0.10280 | 0.00404 | 0.25494 | 0.16590 | 0/1 | 0/2 | 0/3 | 1/1/1 |
| y20 | 0.76379 | 0.88263 | 0.11884 | 0.01604 | 0.22434 | 0.21684 | 0/2 | 0/1 | 0/4 | 1/2/2 |
| h20 | 0.73503 | 0.87317 | 0.13814 | 0.01929 | 0.20865 | 0.30786 | 0/4 | 0/2 | 0/3 | 1/1/2 |
| y21 | 0.73603 | 0.87368 | 0.13765 | -0.00048 | 0.20083 | 0.28866 | 0/2 | 0/2 | 0/3 | 1/1/2 |
| h21 | 0.73853 | 0.87286 | 0.13433 | -0.00332 | 0.18102 | 0.25914 | 0/7 | 0/1 | 0/3 | 1/1/2 |
| y22 | 0.86118 | 0.93078 | 0.06960 | -0.06473 | -0.04478 | 0.12703 | 0/5 | 0/1 | 0/3 | 0/1/2 |
| h22 | 0.84706 | 0.94292 | 0.09586 | 0.02627 | 0.01627 | 0.40982 | 8/15 | 1/1 | 0/9 | 0/1/2 |
| y23 | 0.84932 | 0.94303 | 0.09371 | -0.00216 | 0.00319 | 0.39304 | 9/15 | 1/1 | 0/9 | 0/1/2 |
| h23 | 0.61957 | 0.91435 | 0.29478 | 0.20107 | 0.47585 | 0.62523 | 36/36 | 7/7 | 21/26 | 6/6/4 |
| y24 | 0.61876 | 0.91402 | 0.29525 | 0.00047 | 0.47864 | 0.62941 | 36/36 | 7/7 | 21/26 | 6/6/4 |
| h24 | 0.58930 | 0.89957 | 0.31027 | 0.01501 | 0.47382 | 0.57942 | 36/36 | 7/7 | 24/31 | 6/4/5 |
| y25 | 0.58913 | 0.89997 | 0.31084 | 0.00057 | 0.47500 | 0.58246 | 36/36 | 7/7 | 24/31 | 6/4/5 |
| h25 | 0.57227 | 0.89391 | 0.32164 | 0.01080 | 0.46412 | 0.55245 | 36/36 | 7/7 | 24/32 | 6/4/5 |
| y26 | 0.57305 | 0.89405 | 0.32100 | -0.00064 | 0.46279 | 0.55231 | 36/36 | 7/7 | 24/32 | 6/2/5 |
| h26 | 0.54339 | 0.89818 | 0.35479 | 0.03379 | 0.51222 | 0.58729 | 36/36 | 7/7 | 28/33 | 6/2/5 |
| y27 | 0.54309 | 0.89835 | 0.35526 | 0.00047 | 0.51110 | 0.58594 | 36/36 | 7/7 | 28/33 | 6/2/6 |
| h27 | 0.59106 | 0.89033 | 0.29927 | -0.05599 | 0.40996 | 0.50893 | 34/34 | 7/7 | 22/30 | 5/2/5 |
| Exit | 0.59199 | 0.89165 | 0.29967 | 0.00040 | 0.38144 | 0.49207 | 34/34 | 7/7 | 20/30 | 4/1/6 |

| I step | Add R² | Joint R² | U | Step Δ | Cos | Residual cos | ADD lens | SUB lens | CV | AS |
|---|---|---|---|---|---|---|---|---|---|---|
| y0 | 0.99999 | 1.00000 | 0.00001 | 0.00001 | -0.05126 | 0.02834 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| h0 | 0.99995 | 0.99998 | 0.00003 | 0.00002 | -0.00159 | 0.10141 | 0/5 | 0/1 | 0/0 | 1/1/1 |
| y1 | 0.97560 | 0.98575 | 0.01015 | 0.01011 | 0.08235 | 0.07596 | 0/3 | 0/1 | 0/1 | 1/1/1 |
| h1 | 0.98055 | 0.98864 | 0.00809 | -0.00206 | 0.12009 | 0.04977 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| y2 | 0.98331 | 0.99049 | 0.00719 | -0.00090 | 0.08138 | 0.07416 | 0/0 | 0/0 | 0/5 | 1/1/1 |
| h2 | 0.98055 | 0.98999 | 0.00944 | 0.00225 | 0.03737 | 0.14805 | 0/1 | 0/1 | 0/1 | 1/1/1 |
| y3 | 0.98045 | 0.98944 | 0.00899 | -0.00045 | 0.04064 | 0.09233 | 0/1 | 0/1 | 0/3 | 1/1/0 |
| h3 | 0.97983 | 0.98886 | 0.00902 | 0.00003 | 0.13061 | 0.07274 | 0/0 | 0/0 | 0/1 | 0/1/1 |
| y4 | 0.97980 | 0.98818 | 0.00839 | -0.00064 | 0.14647 | 0.06329 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| h4 | 0.97990 | 0.98860 | 0.00870 | 0.00031 | 0.16056 | 0.03260 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| y5 | 0.95851 | 0.98127 | 0.02276 | 0.01406 | 0.18189 | 0.01545 | 0/5 | 0/1 | 0/4 | 1/1/1 |
| h5 | 0.96029 | 0.98152 | 0.02124 | -0.00152 | 0.23890 | 0.04861 | 0/1 | 0/1 | 0/2 | 1/1/1 |
| y6 | 0.90551 | 0.94994 | 0.04443 | 0.02320 | 0.17723 | -0.01047 | 0/0 | 0/0 | 0/2 | 0/1/2 |
| h6 | 0.90319 | 0.95047 | 0.04728 | 0.00285 | 0.21949 | 0.00698 | 0/5 | 0/1 | 0/4 | 0/1/0 |
| y7 | 0.88713 | 0.94312 | 0.05599 | 0.00871 | 0.16582 | 0.03197 | 0/2 | 0/1 | 0/2 | 1/1/1 |
| h7 | 0.87891 | 0.93952 | 0.06061 | 0.00462 | 0.11641 | 0.08373 | 0/0 | 0/1 | 0/2 | 1/1/1 |
| y8 | 0.86563 | 0.93095 | 0.06532 | 0.00471 | 0.09273 | 0.05561 | 0/0 | 0/1 | 0/1 | 1/1/1 |
| h8 | 0.85733 | 0.92850 | 0.07118 | 0.00585 | 0.13655 | 0.06995 | 0/4 | 0/1 | 0/1 | 1/1/1 |
| y9 | 0.86392 | 0.93165 | 0.06773 | -0.00345 | 0.11419 | 0.08344 | 0/5 | 0/1 | 0/1 | 1/1/1 |
| h9 | 0.87712 | 0.94056 | 0.06343 | -0.00430 | 0.07867 | 0.08385 | 0/0 | 0/1 | 1/1 | 1/1/2 |
| y10 | 0.86591 | 0.93443 | 0.06853 | 0.00509 | 0.07648 | 0.06286 | 0/1 | 0/1 | 1/1 | 1/1/2 |
| h10 | 0.88309 | 0.94699 | 0.06390 | -0.00462 | 0.15715 | 0.20191 | 0/1 | 0/2 | 1/1 | 1/1/1 |
| y11 | 0.87963 | 0.94479 | 0.06516 | 0.00126 | 0.15795 | 0.19763 | 0/3 | 0/2 | 1/1 | 1/1/1 |
| h11 | 0.88248 | 0.94379 | 0.06131 | -0.00385 | 0.20684 | 0.18264 | 0/2 | 0/1 | 0/1 | 1/1/0 |
| y12 | 0.88131 | 0.94373 | 0.06242 | 0.00112 | 0.20596 | 0.18022 | 0/1 | 0/1 | 0/1 | 0/1/0 |
| h12 | 0.87526 | 0.94121 | 0.06595 | 0.00353 | 0.21114 | 0.17653 | 0/2 | 0/1 | 0/2 | 1/1/0 |
| y13 | 0.86499 | 0.93545 | 0.07047 | 0.00451 | 0.18316 | 0.18038 | 0/2 | 0/1 | 1/2 | 1/1/2 |
| h13 | 0.85587 | 0.92973 | 0.07386 | 0.00339 | 0.15537 | 0.18668 | 0/2 | 0/1 | 0/2 | 1/1/2 |
| y14 | 0.85583 | 0.93010 | 0.07426 | 0.00040 | 0.15743 | 0.17537 | 0/2 | 0/1 | 0/2 | 1/1/2 |
| h14 | 0.84827 | 0.92827 | 0.08000 | 0.00574 | 0.14384 | 0.14449 | 0/2 | 0/1 | 0/4 | 1/1/2 |
| y15 | 0.84060 | 0.92498 | 0.08437 | 0.00437 | 0.14833 | 0.15778 | 0/2 | 0/1 | 0/4 | 1/1/2 |
| h15 | 0.83804 | 0.92377 | 0.08574 | 0.00137 | 0.17811 | 0.16362 | 0/2 | 0/1 | 0/4 | 1/1/1 |
| y16 | 0.82483 | 0.91669 | 0.09186 | 0.00612 | 0.16536 | 0.17536 | 0/2 | 0/1 | 0/4 | 1/1/2 |
| h16 | 0.81846 | 0.91247 | 0.09402 | 0.00216 | 0.15516 | 0.18921 | 0/1 | 0/1 | 0/4 | 1/1/2 |
| y17 | 0.81764 | 0.91254 | 0.09491 | 0.00089 | 0.16026 | 0.19425 | 0/1 | 0/1 | 0/4 | 1/1/2 |
| h17 | 0.81668 | 0.91416 | 0.09748 | 0.00258 | 0.21831 | 0.23067 | 0/3 | 0/1 | 0/4 | 1/1/2 |
| y18 | 0.81939 | 0.91560 | 0.09621 | -0.00128 | 0.20562 | 0.21817 | 0/1 | 0/1 | 0/4 | 1/1/2 |
| h18 | 0.81576 | 0.91537 | 0.09961 | 0.00340 | 0.21425 | 0.21519 | 0/1 | 0/1 | 0/4 | 1/2/2 |
| y19 | 0.81319 | 0.91253 | 0.09934 | -0.00026 | 0.21211 | 0.21348 | 0/3 | 0/1 | 0/4 | 1/1/2 |
| h19 | 0.80320 | 0.90665 | 0.10344 | 0.00410 | 0.24489 | 0.18985 | 0/1 | 0/1 | 0/3 | 1/1/1 |
| y20 | 0.75563 | 0.88013 | 0.12450 | 0.02105 | 0.22108 | 0.24407 | 0/2 | 0/1 | 0/5 | 1/1/2 |
| h20 | 0.72180 | 0.86965 | 0.14785 | 0.02335 | 0.21390 | 0.35443 | 0/5 | 0/2 | 0/5 | 1/1/2 |
| y21 | 0.72205 | 0.86984 | 0.14779 | -0.00005 | 0.20953 | 0.33502 | 0/2 | 0/2 | 0/6 | 1/1/2 |
| h21 | 0.72617 | 0.86852 | 0.14235 | -0.00544 | 0.18944 | 0.29278 | 0/7 | 0/1 | 0/4 | 1/1/2 |
| y22 | 0.85759 | 0.93042 | 0.07284 | -0.06951 | -0.04640 | 0.14275 | 0/5 | 0/1 | 0/3 | 0/1/2 |
| h22 | 0.83659 | 0.94043 | 0.10385 | 0.03101 | 0.03677 | 0.41084 | 10/15 | 1/1 | 0/9 | 0/1/2 |
| y23 | 0.83944 | 0.94066 | 0.10122 | -0.00262 | 0.02361 | 0.39213 | 10/15 | 1/1 | 0/9 | 0/1/2 |
| h23 | 0.59968 | 0.91246 | 0.31278 | 0.21156 | 0.52438 | 0.63803 | 36/36 | 7/7 | 22/27 | 6/6/5 |
| y24 | 0.59939 | 0.91231 | 0.31292 | 0.00014 | 0.52580 | 0.64330 | 36/36 | 7/7 | 22/28 | 6/6/5 |
| h24 | 0.56722 | 0.89644 | 0.32922 | 0.01630 | 0.51796 | 0.59630 | 36/36 | 7/7 | 26/33 | 6/4/5 |
| y25 | 0.56687 | 0.89691 | 0.33004 | 0.00082 | 0.51949 | 0.59921 | 36/36 | 7/7 | 26/33 | 6/4/5 |
| h25 | 0.55116 | 0.88950 | 0.33834 | 0.00830 | 0.50004 | 0.56458 | 36/36 | 7/7 | 26/33 | 6/5/5 |
| y26 | 0.55182 | 0.88969 | 0.33787 | -0.00047 | 0.49931 | 0.56503 | 36/36 | 7/7 | 26/33 | 6/5/5 |
| h26 | 0.52430 | 0.89416 | 0.36986 | 0.03198 | 0.53962 | 0.59076 | 36/36 | 7/7 | 28/33 | 6/2/6 |
| y27 | 0.52438 | 0.89436 | 0.36998 | 0.00012 | 0.53832 | 0.59029 | 36/36 | 7/7 | 28/33 | 6/2/6 |
| h27 | 0.57045 | 0.88645 | 0.31601 | -0.05397 | 0.44768 | 0.51671 | 35/35 | 7/7 | 23/32 | 6/3/5 |
| Exit | 0.56898 | 0.88665 | 0.31767 | 0.00166 | 0.42905 | 0.49440 | 35/35 | 7/7 | 24/30 | 5/5/6 |

| S step | Add R² | Joint R² | U | Step Δ | Cos | Residual cos | ADD lens | SUB lens | CV | AS |
|---|---|---|---|---|---|---|---|---|---|---|
| y0 | 0.99274 | 0.99697 | 0.00423 | 0.00423 | -0.31744 | -0.36039 | 0/0 | 0/0 | 0/2 | 0/1/1 |
| h0 | 0.99498 | 0.99752 | 0.00255 | -0.00168 | -0.07908 | -0.09320 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| y1 | 0.98784 | 0.99548 | 0.00764 | 0.00509 | -0.08909 | -0.35500 | 0/0 | 0/0 | 0/0 | 0/1/1 |
| h1 | 0.99283 | 0.99733 | 0.00450 | -0.00314 | -0.07521 | -0.25361 | 0/3 | 0/1 | 0/1 | 0/1/1 |
| y2 | 0.99216 | 0.99610 | 0.00394 | -0.00056 | -0.04751 | -0.23647 | 0/3 | 0/0 | 0/4 | 0/1/1 |
| h2 | 0.99196 | 0.99593 | 0.00398 | 0.00003 | -0.09113 | -0.24435 | 0/3 | 0/0 | 0/6 | 0/1/1 |
| y3 | 0.99333 | 0.99654 | 0.00321 | -0.00076 | -0.09003 | -0.20534 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| h3 | 0.99306 | 0.99628 | 0.00322 | 0.00000 | -0.09944 | -0.23574 | 0/3 | 0/0 | 0/3 | 0/1/1 |
| y4 | 0.97695 | 0.98479 | 0.00784 | 0.00462 | 0.06897 | -0.10410 | 0/3 | 0/1 | 1/2 | 1/1/0 |
| h4 | 0.97796 | 0.98639 | 0.00844 | 0.00060 | 0.10753 | -0.10822 | 0/3 | 0/1 | 1/2 | 1/1/0 |
| y5 | 0.97832 | 0.98657 | 0.00826 | -0.00018 | 0.07933 | -0.06782 | 0/3 | 0/1 | 0/3 | 1/1/0 |
| h5 | 0.97777 | 0.98641 | 0.00864 | 0.00039 | 0.11741 | -0.07922 | 0/3 | 0/1 | 0/3 | 1/1/0 |
| y6 | 0.97728 | 0.98627 | 0.00899 | 0.00035 | 0.11820 | -0.05779 | 0/4 | 0/1 | 0/2 | 1/1/0 |
| h6 | 0.97791 | 0.98699 | 0.00908 | 0.00009 | 0.14577 | -0.05718 | 0/2 | 0/1 | 0/2 | 1/1/0 |
| y7 | 0.97550 | 0.98604 | 0.01053 | 0.00145 | 0.17534 | -0.03578 | 0/0 | 0/0 | 0/3 | 1/1/0 |
| h7 | 0.97461 | 0.98611 | 0.01150 | 0.00097 | 0.15674 | -0.03835 | 0/0 | 0/0 | 0/3 | 1/1/0 |
| y8 | 0.96300 | 0.98289 | 0.01989 | 0.00839 | 0.19456 | 0.05474 | 0/0 | 0/0 | 0/2 | 2/1/1 |
| h8 | 0.96196 | 0.98327 | 0.02132 | 0.00142 | 0.28991 | 0.09288 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| y9 | 0.96301 | 0.98371 | 0.02071 | -0.00061 | 0.25550 | 0.10717 | 0/0 | 0/0 | 0/2 | 2/1/1 |
| h9 | 0.96181 | 0.98366 | 0.02185 | 0.00114 | 0.26777 | 0.09081 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| y10 | 0.95884 | 0.98239 | 0.02354 | 0.00169 | 0.24594 | 0.10528 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| h10 | 0.95889 | 0.98214 | 0.02325 | -0.00029 | 0.24957 | 0.09181 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| y11 | 0.95599 | 0.98045 | 0.02446 | 0.00121 | 0.25735 | 0.08700 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| h11 | 0.95569 | 0.98107 | 0.02538 | 0.00092 | 0.26666 | 0.08051 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| y12 | 0.95568 | 0.98011 | 0.02444 | -0.00094 | 0.26460 | 0.07646 | 0/0 | 0/0 | 0/3 | 1/2/2 |
| h12 | 0.95478 | 0.98050 | 0.02572 | 0.00129 | 0.27722 | 0.08568 | 0/0 | 0/0 | 0/3 | 1/1/2 |
| y13 | 0.96587 | 0.98207 | 0.01620 | -0.00953 | 0.24355 | 0.08891 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| h13 | 0.96759 | 0.98321 | 0.01561 | -0.00058 | 0.26216 | 0.07273 | 0/0 | 0/0 | 0/2 | 1/1/0 |
| y14 | 0.96417 | 0.98107 | 0.01691 | 0.00129 | 0.27148 | 0.06962 | 0/0 | 0/0 | 0/3 | 1/1/0 |
| h14 | 0.96429 | 0.98174 | 0.01746 | 0.00055 | 0.29621 | 0.08154 | 0/0 | 0/0 | 0/1 | 1/1/0 |
| y15 | 0.95265 | 0.97523 | 0.02259 | 0.00513 | 0.27979 | 0.09432 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| h15 | 0.95565 | 0.97666 | 0.02101 | -0.00158 | 0.27692 | 0.08674 | 0/0 | 0/0 | 0/1 | 1/1/0 |
| y16 | 0.94203 | 0.96834 | 0.02631 | 0.00531 | 0.22848 | 0.02764 | 0/2 | 0/0 | 0/1 | 1/1/1 |
| h16 | 0.94499 | 0.97034 | 0.02535 | -0.00096 | 0.23506 | 0.04206 | 0/3 | 0/0 | 0/2 | 1/1/1 |
| y17 | 0.92970 | 0.96236 | 0.03265 | 0.00730 | 0.24750 | -0.00609 | 0/5 | 0/1 | 0/2 | 1/1/1 |
| h17 | 0.92710 | 0.96191 | 0.03481 | 0.00216 | 0.22330 | -0.06464 | 0/7 | 0/1 | 0/3 | 1/1/1 |
| y18 | 0.91731 | 0.95775 | 0.04044 | 0.00562 | 0.21866 | -0.08072 | 0/3 | 0/1 | 0/2 | 0/1/1 |
| h18 | 0.92140 | 0.96071 | 0.03931 | -0.00113 | 0.23317 | -0.14014 | 0/0 | 0/0 | 0/4 | 0/1/1 |
| y19 | 0.91565 | 0.95730 | 0.04165 | 0.00234 | 0.23450 | -0.13619 | 0/2 | 0/0 | 0/4 | 0/1/1 |
| h19 | 0.91853 | 0.95848 | 0.03995 | -0.00170 | 0.22121 | -0.14802 | 0/3 | 0/0 | 0/4 | 1/1/1 |
| y20 | 0.90073 | 0.94462 | 0.04389 | 0.00395 | 0.20158 | -0.13495 | 0/2 | 0/0 | 0/4 | 1/1/1 |
| h20 | 0.90038 | 0.94403 | 0.04365 | -0.00025 | 0.23581 | -0.15357 | 0/3 | 0/0 | 0/4 | 1/1/1 |
| y21 | 0.88892 | 0.93621 | 0.04728 | 0.00364 | 0.24620 | -0.09672 | 0/3 | 0/1 | 0/1 | 1/1/1 |
| h21 | 0.88938 | 0.93478 | 0.04540 | -0.00188 | 0.23323 | -0.08507 | 0/1 | 0/0 | 0/1 | 1/1/0 |
| y22 | 0.89058 | 0.93553 | 0.04495 | -0.00045 | 0.25946 | -0.07638 | 0/0 | 0/0 | 0/1 | 1/1/0 |
| h22 | 0.89359 | 0.93543 | 0.04184 | -0.00311 | 0.19040 | -0.03445 | 0/0 | 0/0 | 0/1 | 1/1/0 |
| y23 | 0.89244 | 0.93493 | 0.04250 | 0.00066 | 0.19550 | -0.01954 | 0/0 | 0/0 | 0/1 | 1/1/0 |
| h23 | 0.90225 | 0.93995 | 0.03770 | -0.00479 | 0.20733 | -0.02565 | 0/0 | 0/0 | 0/2 | 1/1/0 |
| y24 | 0.96394 | 0.97711 | 0.01316 | -0.02454 | -0.02386 | -0.03399 | 0/0 | 0/0 | 0/1 | 1/2/0 |
| h24 | 0.97229 | 0.98168 | 0.00939 | -0.00377 | -0.03884 | 0.03609 | 0/0 | 0/0 | 0/3 | 1/1/0 |
| y25 | 0.97051 | 0.98154 | 0.01103 | 0.00163 | -0.04461 | 0.07895 | 0/5 | 0/0 | 0/1 | 1/1/1 |
| h25 | 0.97576 | 0.98431 | 0.00854 | -0.00248 | -0.01203 | 0.10725 | 2/5 | 0/0 | 0/0 | 1/1/2 |
| y26 | 0.97440 | 0.98349 | 0.00908 | 0.00054 | 0.00200 | 0.08403 | 3/8 | 0/0 | 0/0 | 1/1/1 |
| h26 | 0.97157 | 0.98252 | 0.01095 | 0.00186 | 0.07517 | 0.07188 | 3/10 | 0/1 | 0/4 | 1/2/1 |
| y27 | 0.97138 | 0.98240 | 0.01102 | 0.00007 | 0.07400 | 0.07762 | 3/10 | 0/1 | 0/3 | 1/1/1 |
| h27 | 0.96482 | 0.97885 | 0.01403 | 0.00301 | 0.16022 | 0.02139 | 11/15 | 1/1 | 0/2 | 1/1/0 |
| y28 | 0.96447 | 0.97865 | 0.01417 | 0.00014 | 0.15668 | 0.02367 | 15/15 | 1/1 | 0/2 | 1/1/0 |
| h28 | 0.95562 | 0.97377 | 0.01814 | 0.00397 | 0.18192 | 0.09677 | 15/15 | 2/2 | 1/5 | 1/1/2 |
| y29 | 0.95550 | 0.97355 | 0.01804 | -0.00010 | 0.17072 | 0.09902 | 13/13 | 2/2 | 1/6 | 1/1/2 |
| h29 | 0.94861 | 0.96957 | 0.02097 | 0.00292 | 0.18428 | 0.13464 | 14/14 | 0/0 | 1/7 | 1/1/2 |
| y30 | 0.94989 | 0.96993 | 0.02004 | -0.00093 | 0.18707 | 0.12543 | 14/14 | 0/0 | 1/5 | 1/1/1 |
| h30 | 0.94848 | 0.96868 | 0.02020 | 0.00016 | 0.16469 | 0.10628 | 9/9 | 1/1 | 1/4 | 1/1/0 |
| y31 | 0.94876 | 0.96890 | 0.02015 | -0.00005 | 0.15967 | 0.10631 | 8/8 | 1/1 | 1/5 | 1/1/0 |
| h31 | 0.95295 | 0.97078 | 0.01783 | -0.00232 | 0.16658 | 0.14329 | 3/3 | 0/0 | 1/4 | 0/1/1 |
| Exit | 0.95676 | 0.97398 | 0.01722 | -0.00061 | 0.14393 | 0.24325 | 3/3 | 0/0 | 0/5 | 0/1/3 |

| H step | Add R² | Joint R² | U | Step Δ | Cos | Residual cos | ADD lens | SUB lens | CV | AS |
|---|---|---|---|---|---|---|---|---|---|---|
| y0 | 0.99407 | 0.99608 | 0.00201 | 0.00201 | 0.01743 | -0.04309 | 0/0 | 0/0 | 0/2 | 1/1/0 |
| h0 | 0.99404 | 0.99608 | 0.00204 | 0.00003 | 0.02036 | -0.04707 | 0/0 | 0/1 | 0/2 | 1/1/1 |
| y1 | 0.99120 | 0.99439 | 0.00319 | 0.00115 | 0.04630 | -0.02158 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| h1 | 0.99108 | 0.99429 | 0.00321 | 0.00002 | 0.04493 | -0.02072 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| y2 | 0.99181 | 0.99479 | 0.00298 | -0.00024 | 0.03380 | 0.03630 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| h2 | 0.99177 | 0.99474 | 0.00297 | -0.00001 | 0.04933 | 0.02650 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| y3 | 0.99098 | 0.99421 | 0.00322 | 0.00026 | 0.04386 | 0.04403 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| h3 | 0.99083 | 0.99406 | 0.00323 | 0.00001 | 0.05521 | 0.03936 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| y4 | 0.99075 | 0.99392 | 0.00317 | -0.00007 | 0.06312 | 0.01920 | 0/0 | 0/0 | 0/1 | 1/0/2 |
| h4 | 0.99042 | 0.99371 | 0.00329 | 0.00012 | 0.07142 | 0.01349 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| y5 | 0.98981 | 0.99331 | 0.00350 | 0.00021 | 0.07127 | 0.01031 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| h5 | 0.98954 | 0.99313 | 0.00359 | 0.00009 | 0.08259 | 0.01609 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| y6 | 0.98948 | 0.99308 | 0.00360 | 0.00001 | 0.08450 | 0.01414 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| h6 | 0.98949 | 0.99306 | 0.00357 | -0.00003 | 0.09103 | 0.01577 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| y7 | 0.99013 | 0.99344 | 0.00330 | -0.00026 | 0.06875 | 0.01042 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| h7 | 0.99009 | 0.99340 | 0.00331 | 0.00000 | 0.06794 | 0.00831 | 0/0 | 0/0 | 0/1 | 1/1/1 |
| y8 | 0.99134 | 0.99428 | 0.00294 | -0.00037 | 0.05504 | 0.01464 | 0/0 | 0/0 | 0/3 | 1/1/2 |
| h8 | 0.99123 | 0.99419 | 0.00296 | 0.00002 | 0.06363 | 0.01448 | 0/0 | 0/0 | 0/2 | 1/1/2 |
| y9 | 0.99132 | 0.99422 | 0.00290 | -0.00006 | 0.06845 | 0.01270 | 0/0 | 0/0 | 0/1 | 1/1/2 |
| h9 | 0.99115 | 0.99411 | 0.00296 | 0.00005 | 0.07494 | 0.01066 | 0/0 | 0/0 | 0/2 | 1/1/1 |
| y10 | 0.99128 | 0.99417 | 0.00289 | -0.00007 | 0.07537 | 0.01085 | 0/0 | 0/0 | 0/3 | 1/1/1 |
| h10 | 0.99102 | 0.99401 | 0.00298 | 0.00009 | 0.08516 | 0.00914 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| y11 | 0.99095 | 0.99400 | 0.00306 | 0.00007 | 0.07623 | -0.00250 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| h11 | 0.99058 | 0.99374 | 0.00316 | 0.00010 | 0.07220 | -0.00633 | 0/0 | 0/0 | 0/4 | 1/1/1 |
| Exit | 0.99037 | 0.99361 | 0.00324 | 0.00009 | 0.06226 | -0.00659 | 0/0 | 0/0 | 0/3 | 1/1/1 |
