# W9-A · What makes the seven pairs split? Where does number order survive?

LPI-210 · Peel 2 · 20 December 2026 · [Probe](scripts/probe_w9a_causal_opposition_and_numberline.py) · [Full precision](w9a_results.json) · [Receipt](RECEIPT_W9A.md) · [W8-A](SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md)

**Negative feedback matters for unanimity, but the average split survives its removal.** Deleting the negative response along attention changes the raw CKA gain from +0.003310 to +0.003435 and the neighbor loss from −0.004406 to −0.004023. The joint sign count falls from 7/7 to 3/7. The three Qwen–Smol pairs lose the CKA gain. Instruct–Hone gains neighbors instead. The matched perturbation also breaks unanimity (5/7), so the sign count alone cannot identify the mechanism.

**Single digits give the clearest number geometry.** All 15 checkpoint–frame combinations have Euclidean distance ρ of 0.9063–0.9374 with log(1+n) distance, each p = 1/501. All 21 cross-family comparisons have top-three Procrustes R² of 0.8591–0.9589, each p = 1/501. The three lineages share a close approximation. Exact congruence fails. Longer numbers expose sensitivity to both the frame and tokenization.

## T1 · Replay and controls

The probe uses the [W8-A decoder and metric helpers](scripts/probe_w8a_minimal_input_fingerprints.py) and checks both input file hashes. The joint prefix tree preserves the framed W8-A rows for Qwen and Smol, including the matrix dimensions used for their reference outputs. FP32 native states use the last actual token, with no special tokens or chat template. Hone reuses six blocks twice, including step modulation, before its final mixer. Local edits and Gram calculations use FP64. Native residual additions retain their FP32 rounding. Each edited call starts from the observed input. Both members of each pair receive the same kind of edit. There is no downstream replay.

| Key | Checkpoint | Calls | Middle inclusive | Nine samples | Positive gains / middle items |
| --- | --- | --- | --- | --- | --- |
| Q | Qwen2.5-0.5B | 24 | 4–19 | 0 3 6 9 12 15 18 21 23 | 2 / 1024 |
| B | Qwen2.5-1.5B | 28 | 4–23 | 0 3 7 10 14 17 21 24 27 | 15 / 1280 |
| I | Qwen2.5-1.5B-Instruct | 28 | 4–23 | 0 3 7 10 14 17 21 24 27 | 12 / 1280 |
| S | SmolLM2-360M | 32 | 5–26 | 0 4 8 12 16 20 24 28 31 | 107 / 1408 |
| H | Hone-0-v2-600Cell-Muon-125M | 12 | 2–9 | 0 1 3 4 6 7 9 10 11 | 30 / 512 |

All 64 framed strings, token IDs, counts, offsets, middle calls, samples and checkpoint pins were checked against W8-A. Every per-item native response coefficient matched exactly. Maximum absolute discrepancy across 28 native pair deltas was 1.128 × 10⁻¹⁵ or less. Calls have equal intervals within each middle stack. Each pair uses all intersections weighted by length, exactly as in W8-A. Means give the seven pairs equal weight. They share checkpoints, and three models share Qwen ancestry.

**Permutation convention.** Each test uses 500 PCG64 random item permutations (seed 2100901 + item count), held fixed across calls and stages. Relabel the right side for cross-model metrics and the numeric labels for order. The mean surgery test applies the same right permutation to all seven comparisons. This is a paired correspondence reference, with no assumption of seven independent replications. Reported p values use (1 + exceedances)/501 with 10⁻¹² tie tolerance. Changes use twice the smaller inclusive tail capped at one. These are Monte Carlo tests, without multiplicity adjustment. They assess stimulus correspondence. They cannot give uncertainty over new checkpoints, control draws or training runs.

## T2–T3 · Removing the signed response

Write y = x+a, m = f(y), b = f(x), r = m−b, g = (r·a)/‖a‖² and q = min(0,g)a. The function f includes the model’s post-attention RMS normalization. The four states are native h, y+b, h−q and h−‖q‖u. Each u comes from an independent Gaussian row, projected twice off an orthonormal basis of span(a,x), then normalized. Across calls the largest absolute cosine with x or a was below 1.67 × 10⁻¹⁶ and maximum relative norm error was below 1.23 × 10⁻¹⁵. One deterministic control draw per item and call tests magnitude sensitivity.

CKA uses double-centered linear Grams. Mantel uses average ranks of off-diagonal cosine similarities. mKNN@5 uses directed cosine top fives excluding self, ties by item order. Tail CKA removes each state's own leading 16 uncentered singular directions over all 64 items before centering. Its change includes refitting those directions.

The first four rows give changes from y. Parentheses show **two-sided p numerators over 501**.

| Contrast | CKA | mKNN@5 | Mantel ρ | Tail CKA |
| --- | --- | --- | --- | --- |
| Native | 0.0033105 (2) | -0.0044065 (2) | 0.0052007 (22) | -0.0014477 (460) |
| No response | 0.0006710 (12) | -0.0054297 (2) | 0.0073468 (10) | -0.0018038 (322) |
| Cancel off | 0.0034352 (2) | -0.0040234 (4) | 0.0051674 (20) | -0.0004777 (260) |
| Matched | 0.0033454 (22) | -0.0045936 (2) | 0.0042819 (48) | 0.0033094 (2) |
| No response − native | -0.0026395 (2) | -0.0010232 (166) | 0.0021461 (172) | -0.0003562 (156) |
| Cancel off − native | 0.0001247 (6) | 0.0003830 (312) | -0.0000332 (476) | 0.0009700 (26) |
| Matched − native | 0.0000349 (2) | -0.0001872 (332) | -0.0009188 (4) | 0.0047570 (2) |
| Cancel off − matched | 0.0000898 (2) | 0.0005702 (244) | 0.0008856 (146) | -0.0037870 (2) |

**Which part matters?** Keeping b alone leaves 20.3% of the mean raw CKA gain and a larger mean neighbor loss. Restoring r−q adds +0.0027642 CKA and +0.0014063 mKNN relative to that state. Restoring q last subtracts 0.0001247 CKA and 0.0003830 mKNN. Thus the remainder supplies most of the global gain on this path. The local loss already appears with b. This telescoping comparison is order dependent because both scores are nonlinear. Deleting q recovers only 8.7% of the average local loss, with p₂ = 312/501 against native. The matched edit recovers none on average. It flips mean tail CKA positive, a warning against interpreting the tail shift as specific to q.

### Every pair

Cells give ΔCKA / ΔmKNN / ΔMantel / Δtail CKA. Across states in column order, positive CKA counts are 7, 4, 4, 5 and negative mKNN counts are 7, 5, 6, 7. The joint counts are 7, 4, 3, 5.

| Pair | Native | No response | Cancel off | Matched |
| --- | --- | --- | --- | --- |
| QS | 0.001124 / -0.001296 / 0.001893 / -0.009077 | -0.000821 / -0.001687 / 0.000366 / -0.010077 | -0.000110 / -0.004528 / 0.001181 / -0.008288 | 0.000497 / -0.001776 / 0.001319 / -0.006597 |
| QH | 0.003467 / -0.009961 / 0.008128 / -0.001897 | 0.000845 / -0.016406 / 0.011796 / -0.001584 | 0.004754 / -0.006250 / 0.009306 / -0.000806 | 0.004548 / -0.009180 / 0.008360 / 0.003552 |
| BS | 0.000099 / -0.004943 / -0.001430 / 0.001243 | -0.001198 / 0.003281 / 0.007299 / 0.001691 | -0.000077 / -0.008352 / 0.000521 / 0.001948 | -0.001189 / -0.005327 / -0.002857 / 0.004146 |
| BH | 0.005094 / -0.007500 / 0.009083 / -0.001492 | 0.000721 / -0.014219 / 0.004559 / -0.001363 | 0.005759 / -0.005547 / 0.005921 / -0.000539 | 0.006150 / -0.009531 / 0.007643 / 0.006950 |
| IS | 0.000196 / -0.002188 / -0.002354 / 0.000980 | -0.001013 / 0.005611 / 0.009180 / 0.001201 | -0.000487 / -0.004673 / 0.000530 / 0.002168 | -0.001210 / -0.002273 / -0.004035 / 0.003681 |
| IH | 0.005368 / -0.001797 / 0.008752 / -0.000701 | 0.000888 / -0.004219 / 0.005965 / -0.000897 | 0.005454 / 0.002109 / 0.006267 / 0.000586 | 0.006494 / -0.000625 / 0.007484 / 0.008002 |
| SH | 0.007826 / -0.003161 / 0.012333 / 0.000811 | 0.005276 / -0.010369 / 0.012262 / -0.001598 | 0.008753 / -0.000923 / 0.012446 / 0.001587 | 0.008127 / -0.003445 / 0.012058 / 0.003431 |

On QS, deleting q changes ΔCKA to −0.0001098620 (p₂ = 2/501), while the matched control retains +0.0004965204. On IH, deleting q gives ΔmKNN +0.002109375 (p₂ = 170/501). That sign reversal is descriptive. For BS and IS, even the matched control reverses the small CKA gains.

### The writes themselves

Entries give CKA / mKNN. All 42 primary pair scores have upper p = 1/501. Means for r, q and r−q are 0.789303 / 0.515255, 0.618956 / 0.415554 and 0.800045 / 0.520280.

| Pair | Response | Negative | Remainder | Negative, common support |
| --- | --- | --- | --- | --- |
| QS | 0.8247 / 0.5895 | 0.6562 / 0.4887 | 0.8267 / 0.5968 | 0.6933 / 0.5423 |
| QH | 0.7676 / 0.4840 | 0.6207 / 0.3937 | 0.7673 / 0.4854 | 0.6324 / 0.4248 |
| BS | 0.8187 / 0.5587 | 0.6627 / 0.4611 | 0.8309 / 0.5714 | 0.7017 / 0.5100 |
| BH | 0.7726 / 0.4657 | 0.6085 / 0.3736 | 0.7935 / 0.4678 | 0.6196 / 0.4023 |
| IS | 0.8148 / 0.5491 | 0.6622 / 0.4497 | 0.8282 / 0.5611 | 0.6997 / 0.4975 |
| IH | 0.7706 / 0.4623 | 0.6058 / 0.3676 | 0.7912 / 0.4618 | 0.6137 / 0.3979 |
| SH | 0.7561 / 0.4975 | 0.5165 / 0.3744 | 0.7625 / 0.4977 | 0.5559 / 0.4493 |

The requested `r_orth` equals r−q. Its projection coefficient is max(0,g), so 166 of 5,504 middle rows still have positive parallel response. At Smol call 24 every q vanishes. Ordinary CKA is undefined on that zero cloud, and cosine is undefined on individual zero rows. For the full-weight scores a zero centered Gram contributes zero, zero items have no incoming or outgoing neighbor edges, and the denominator stays 64 × 5. The last column recomputes both scores on common nonzero items, renormalizing over calls with at least six. This retains 21/22 of the interval for pairs containing Smol and all of it otherwise. This sensitivity column is descriptive.

## T1–T2 · Number surface controls

Each panel uses the exact requested list and each of `Input: `, `Number: `, `Value: `. D1 has ten single digits, D2 sixteen two-digit numbers and D3 eleven three-digit numbers. D3 gaps vary from 82 to 90. All computations use the actual values. Each D1 target is one token, with no shared ASCII digit across distinct items. Hone merges the preceding space into some pieces. A fixed target count removes length variation within a frame while leaving token identity, frequency and learned formatting associations available.

| Panel | Q, B, I, S target count | H target count in list order | All pairs | H matched pairs |
| --- | --- | --- | --- | --- |
| D1 | 1 | 1 throughout | 45 | 45 |
| D2 | 2 | 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 2 | 120 | 65 |
| D3 | 3 | 2 1 2 2 2 3 2 2 2 3 2 | 55 | 29 |

These target counts hold in all frames. Total lengths add three tokens except Hone Value, which adds four. The matched calculation retains only dyads equal in both counts, then reranks. A second sensitivity check uses the largest common constant-count subset in all five checkpoints, with new PCA and alignment fits. D2 strict keeps 41, 47, 53, 58, 64, 71, 78, 83, 89, 94, 97. D3 strict keeps 113, 283, 367, 457, 631, 719, 809, 977. These are exploratory subsets chosen after checking tokenization.

For every call, correlate upper-triangle ranks of squared Euclidean distance or 1−cosine with ranks of absolute differences in n, log(1+n) and, for positive panels, log(n). Exact ratios preserve log ties. Partial Spearman removes the same ranked controls from both rank vectors by SVD projection. Controls are ones and tens equality where applicable, hundreds equality on D3, multiset digit overlap and token-count equality. A relative singular-value cutoff of 10⁻¹² discards redundant columns. D1 has control rank zero. Permutations keep controls fixed and rerank permuted numerical gaps, restricting shuffles to token-count strata for matched tests. This reference need not center at zero. Residual association with surface features can remain, and the dyads share items.

### Order across depth

The table averages native matched partial Euclidean ρ for linear distance over five checkpoints and three frames at each sampled depth. The middle statistic elsewhere averages all middle calls independently of this grid.

| Panel | 0/8 | 1/8 | 2/8 | 3/8 | 4/8 | 5/8 | 6/8 | 7/8 | 8/8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| D1 | 0.827 | 0.784 | 0.745 | 0.729 | 0.725 | 0.723 | 0.669 | 0.690 | 0.615 |
| D2 | 0.292 | 0.482 | 0.476 | 0.406 | 0.383 | 0.378 | 0.351 | 0.285 | 0.283 |
| D3 | 0.186 | 0.353 | 0.414 | 0.367 | 0.329 | 0.320 | 0.335 | 0.326 | 0.314 |

**D1.** Linear ρ ranges from 0.6680 to 0.7798 for Euclidean and 0.6466 to 0.7846 for cosine. Log1p reaches 0.9063–0.9374 and 0.9001–0.9386 respectively. Every log1p result has p = 1/501. Euclidean log1p exceeds linear by 0.1434–0.2410 in every case. The preference on ten digits does not identify a psychophysical law.

**D2.** Matched partial Euclidean linear ρ ranges from 0.3847 to 0.7163 for Qwen and Smol (12/12 p = 1/501). Hone Input moves from raw +0.463038 to full partial −0.063769 and matched partial −0.027766 (p = 26/501). Its matched log1p is +0.369725 (14/501). On the strict subset its linear partial rises to +0.207449 (34/501). Across all three frames the Hone linear partial stays negative on matched pairs. A large raw correlation can depend on a segmentation boundary. Switching to a strict subset also narrows the numeric range.

**D3.** Matched partial Euclidean linear ρ is positive in all 15 cells. The 12 Qwen and Smol cells have p ≤ 4/501, while Hone gives +0.144585, +0.231210 and +0.149109 with p numerators 109, 51 and 113. Its matched log1p signs are negative. The Number frame lifts B from +0.325206 on Input to +0.548257. Fixed character length alone does not stabilize the scale.

### Does PC1 order the cloud?

Center each cloud, diagonalize its Gram and use the scores U√λ. Orient PC1 toward increasing n by rank correlation, equivalently taking absolute ρ at each call, including under each permutation. This tests monotonic order. A linear relationship in value would require a separate fit. The variance shares are invariant to label permutations. The last column gives the largest upper p numerator for absolute ρ over the 15 cells.

| Panel | PC1 share | PC1+2 share | PC1 abs ρ | Largest p numerator |
| --- | --- | --- | --- | --- |
| D1 native | 0.2394–0.3368 | 0.4285–0.5515 | 0.7909–0.9730 | 8 |
| D1 tail | 0.1854–0.3543 | 0.3373–0.5299 | 0.1303–0.5136 | 437 |
| D2 native | 0.1627–0.3719 | 0.3028–0.5046 | 0.4186–0.9154 | 43 |
| D2 tail | 0.1592–0.3024 | 0.2889–0.4307 | 0.5610–0.9549 | 10 |
| D3 native | 0.2305–0.3208 | 0.4134–0.5276 | 0.1358–0.5877 | 373 |
| D3 tail | 0.2192–0.3107 | 0.3863–0.4863 | 0.0386–0.7464 | 495 |

A cloud of at most 16 items has rank at most 16, so fitting and deleting 16 directions on that cloud erases it. Instead, for each checkpoint and call, fit the uncentered top 16 right singular directions on W8-A's **64 framed native states** and subtract the projection from every number frame before centering. The calibration set includes the Input digits. This measures sensitivity to that particular basis, with no held-out claim. PC1 ordering falls in 15/15 D1 cells and rises in 15/15 D2 cells. On D1 the native axis orders digits strongly despite explaining at most 33.68% of centered variance.

## T2–T3 · Is the same curve shared?

For each native call pair, compute CKA and cosine Mantel on the full features. Separately center and project each cloud onto its own top three PCs and normalize its score matrix to unit Frobenius norm. For these A and B, orthogonal Procrustes R² = 1 − min ‖A−BQ‖² = 2‖AᵀB‖_* − 1 over Q in O(3), allowing reflections. This symmetric convention removes overall scale. It can give negative values. Refit Q for every permutation and cell, then integrate by interval length. The fits use the same items for alignment and scoring.

Ranges cover seven pairs × three frames. Parentheses count nominal upper p < .05.

| Panel | CKA | Mantel | Procrustes R² |
| --- | --- | --- | --- |
| D1 | 0.9092–0.9830 (21/21) | 0.8491–0.9483 (21/21) | 0.8591–0.9589 (21/21) |
| D2 | 0.6403–0.9422 (21/21) | 0.2944–0.8595 (21/21) | 0.1007–0.7810 (21/21) |
| D2 strict | 0.7537–0.9523 (21/21) | 0.2672–0.8273 (21/21) | 0.4847–0.8229 (21/21) |
| D3 | 0.7063–0.9514 (21/21) | 0.3327–0.8181 (21/21) | -0.0438–0.9174 (13/21) |
| D3 strict | 0.8149–0.9689 (21/21) | 0.2618–0.8394 (17/21) | 0.0341–0.9453 (9/21) |

The weakest D2 fit is SH Input at R² = 0.100741 (7/501). Even weak fits can exceed the permutation baseline. D2 strict has 21/21 Procrustes p = 1/501 while only 6/15 strict linear partial Euclidean correlations reach p < .05. Thus shared shape and numerical order are separable. D3 is an additional diagnostic of this distinction.

### Does the MLP sharpen order?

Each cell gives the mean change in token-matched partial ρ, followed by counts of positive changes and two-sided p < .05 among 15 checkpoint–frame combinations. The paired test uses identical permutations at all three stages. D1 uses the unadjusted ranks because its controls are constant.

| Panel | Distance | Target | Native − pre | Cancel off − pre | Cancel off − native |
| --- | --- | --- | --- | --- | --- |
| D1 | Euclidean | Linear | -0.006427 (0, 3) | -0.006175 (0, 3) | 0.000253 (10, 0) |
| D1 | Euclidean | log1p | -0.001447 (6, 0) | -0.001264 (6, 0) | 0.000183 (10, 0) |
| D1 | Cosine | Linear | -0.005236 (1, 3) | -0.005140 (0, 3) | 0.000096 (6, 0) |
| D1 | Cosine | log1p | -0.001767 (4, 0) | -0.001893 (3, 0) | -0.000126 (7, 0) |
| D2 | Euclidean | Linear | -0.018110 (0, 12) | -0.015537 (0, 12) | 0.002573 (12, 11) |
| D2 | Euclidean | log1p | -0.012272 (0, 4) | -0.010359 (0, 3) | 0.001914 (13, 8) |
| D2 | Cosine | Linear | -0.018490 (1, 12) | -0.015641 (1, 12) | 0.002848 (13, 10) |
| D2 | Cosine | log1p | -0.015890 (0, 10) | -0.011843 (0, 6) | 0.004047 (13, 9) |
| D3 | Euclidean | Linear | -0.011573 (1, 6) | -0.008755 (2, 2) | 0.002818 (13, 5) |
| D3 | Euclidean | log1p | -0.007007 (3, 1) | -0.003785 (4, 0) | 0.003222 (14, 5) |
| D3 | Cosine | Linear | -0.011042 (1, 6) | -0.008743 (3, 7) | 0.002299 (12, 2) |
| D3 | Cosine | log1p | -0.010753 (2, 4) | -0.004919 (3, 2) | 0.005833 (15, 8) |

For linear Euclidean order the MLP reduces ρ in 44/45 cells. Deleting q improves 35/45 versus native, but still leaves 43/45 below pre-MLP. D1 changes from removing q are small and none passes the paired nominal threshold. D2 shows the most consistent partial recovery on this metric. The native MLP attenuates an ordering already present at its input.

## T4 · SOP-27 bedrock ledger

Following the [SOP-27 sieve](SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md), certification here covers algebra or a stated finite implication. A permutation p accompanies an empirical witness when a relabeling test applies. For identities and implementation checks no stochastic null is required. Each verdict covers the associated per-pair, frame and depth entries in the tables and JSON. Counts from dependent cells do not establish population prevalence.

| Claim | T1 check | T2 swap | T3 intervention or null | T4 classification and reason |
| --- | --- | --- | --- | --- |
| The specified surgery removes exactly negative parallel response | All observed gains reproduced | Project on a and its complement | Dotting r−q with a gives max(0,g)‖a‖². The orthogonal complement is unchanged | CERTIFIED_BEDROCK by projection for nonzero a. Matched norm error < 1.23 × 10⁻¹⁵ |
| The remainder is always orthogonal | 166 positive coefficients | Smol alone has 107 | No subtraction on positive rows | FALSE_BEDROCK_SUSPECT by counterexample |
| The mean split requires negative feedback | W8-A 7/7 reproduced | CKA and directed neighbors | After removal +0.003435165109459959 and −0.004023437499999893, p₂ = 2/501 and 4/501 | FALSE_BEDROCK_SUSPECT. Both signs survive |
| Unanimity uniquely diagnoses negative feedback | Native 7/7 | Cancel off 3/7 | Matched 5/7, no response 4/7 | FALSE_BEDROCK_SUSPECT. An unrelated equal-norm edit also breaks unanimity |
| The remainder supplies the global gain and b supplies local loss in general | b alone +0.000671 / −0.005430 | Removing all r costs 0.002640 CKA, p₂ = 2/501 | Cancel minus matched mKNN p₂ = 244/501 | OPEN_BOUNDARY. The path shows sufficiency for the mean signs on these inputs. Interactions and other paths remain |
| Mantel, tail and neighborhoods all follow raw CKA | Native Mantel +0.005201, p₂ = 22/501 | Tail −0.001448, p₂ = 460/501 | Matched tail +0.003309, p₂ = 2/501 | FALSE_BEDROCK_SUSPECT. The metrics disagree |
| Response agreement identifies the causal component | All 42 scores p = 1/501 | q CKA 0.618956 vs remainder 0.800045 | Zero support changes q scores | OPEN_BOUNDARY. Write alignment omits interactions with y and b |
| D1 order can be explained by variation in character length, target count or shared digit count | Ten distinct digits, one target token each | Every one of 45 dyads has the same three controls | Rank design has rank zero. Euclidean log1p p = 1/501 throughout | FALSE_BEDROCK_SUSPECT. These controls have no variation |
| D1 raw and partial rank correlations coincide | 45 dyads | Centered controls vanish | Residual projector is identity, 15/15 equal, log1p p = 1/501 | CERTIFIED_BEDROCK by the zero design |
| A universal log code explains all batteries | D1 log1p dominates | D2 Hone Input linear −0.027766 vs log1p +0.369725 | D3 Hone Input log1p −0.191087, p = 375/501 | FALSE_BEDROCK_SUSPECT for a uniform positive ordering |
| Multi-digit order is independent of segmentation, prefix and digit identity | Qwen and Smol D2/D3 positive | Hone changes under matching and strict subsets | D2 strict 6/15 linear partial tests pass | OPEN_BOUNDARY. Remaining lexical and frequency effects are unmeasured |
| Single-panel top-16 removal can expose a nonzero residual | n = 10, 16, 11 | rank ≤ n before centering | Removing every nonzero singular term leaves zero | FALSE_BEDROCK_SUSPECT. The rank bound is exact |
| One PC completely orders numbers in every basis | D1 native absolute ρ ≤ 0.9731 | D1 tail ≤ 0.5136, D2 tail improves in 15/15 | Largest D1 native p = 8/501, D1 tail 437/501 | FALSE_BEDROCK_SUSPECT. Strong rank order can coexist with modest explained variance |
| The three lineages share exactly congruent normalized top-three curves | R² = 1 iff the minimized squared residual is zero | Even the best D1 middle fit is below 0.959 | Every D1 pair p = 1/501 | FALSE_BEDROCK_SUSPECT. Significance and equality are different tests |
| Approximate alignment reflects an abstract magnitude representation | D1 CKA ≥ 0.9091 | Strict D2 Procrustes 21/21 p = 1/501 even with weak order | Strict D3 Procrustes passes 9/21 | OPEN_BOUNDARY. No symbol remapping, novel notation or held-out transport |
| The MLP universally sharpens order, or canceling q restores pre-MLP order | Native linear Euclidean decreases 44/45 | Cancel off decreases 43/45 vs pre | D2 mean native −0.018110, 12/15 paired tests pass | FALSE_BEDROCK_SUSPECT. The stage contrasts directly contradict both universals |
| Negative feedback determines behavior or training origin | One local intervention per call | Five checkpoints, three lineages | No optimizer assignment or suffix replay | OPEN_BOUNDARY. Evidence is local to geometry |

A discriminating next test would hold out digit identities during alignment and measure transfer across equivalent spellings with independently matched token counts. For the split, compare repeated orthogonal draws and replay the edits through later layers. The current results settle the local necessity question for the mean signs only.

## Numeric appendix

All displayed values are rounded. The [JSON](w9a_results.json) gives full precision, the script and W8-A hashes, versions, paths, weight pins, tokenizer hashes, FP32 digests, inputs and seeds. `schema` specifies array axes. Under `surgery.pairs`, use `middle_cells` for both surgery and curve comparisons, `cell_stage` and `cell_response` for cell scores, and `delta` for all four edits. Under `number` and `constant_stratum`, each frame and battery has model and pair records. For example `number.InputD2.models.H.matched.stage.middle.value[1][0][1][1]` is the native, Euclidean, log1p, partial score. Replace `middle` with `samples` for the nine depths. Every test stores observed values, null means, both counts and both p conventions. `audit` stores the intervention magnitudes and gain signs. Reproduction and R4 hashes are in the receipt.

### Native order by frame and checkpoint

Targets run linear / log1p / log, with log omitted for D1. E denotes Euclidean. Raw E uses all pairs. Parentheses give upper p numerators over 501. PC1 columns give absolute ρ.

| Panel | Frame | Model | Raw E | Matched partial E | Matched partial cosine | PC1 raw / tail |
| --- | --- | --- | --- | --- | --- | --- |
| D1 | Input | Q | 0.707 / 0.912 | 0.707 (1) / 0.912 (1) | 0.708 (1) / 0.912 (1) | 0.864 / 0.130 |
| D1 | Input | B | 0.754 / 0.925 | 0.754 (1) / 0.925 (1) | 0.759 (1) / 0.924 (1) | 0.954 / 0.392 |
| D1 | Input | I | 0.738 / 0.933 | 0.738 (1) / 0.933 (1) | 0.742 (1) / 0.935 (1) | 0.954 / 0.345 |
| D1 | Input | S | 0.778 / 0.937 | 0.778 (1) / 0.937 (1) | 0.780 (1) / 0.939 (1) | 0.973 / 0.355 |
| D1 | Input | H | 0.668 / 0.909 | 0.668 (1) / 0.909 (1) | 0.683 (2) / 0.906 (1) | 0.930 / 0.212 |
| D1 | Number | Q | 0.695 / 0.913 | 0.695 (1) / 0.913 (1) | 0.701 (1) / 0.918 (1) | 0.791 / 0.369 |
| D1 | Number | B | 0.743 / 0.931 | 0.743 (1) / 0.931 (1) | 0.747 (1) / 0.933 (1) | 0.884 / 0.335 |
| D1 | Number | I | 0.721 / 0.928 | 0.721 (1) / 0.928 (1) | 0.727 (1) / 0.933 (1) | 0.899 / 0.284 |
| D1 | Number | S | 0.749 / 0.927 | 0.749 (1) / 0.927 (1) | 0.756 (1) / 0.931 (1) | 0.922 / 0.355 |
| D1 | Number | H | 0.674 / 0.906 | 0.674 (1) / 0.906 (1) | 0.663 (2) / 0.900 (1) | 0.897 / 0.408 |
| D1 | Value | Q | 0.708 / 0.919 | 0.708 (1) / 0.919 (1) | 0.715 (1) / 0.922 (1) | 0.909 / 0.514 |
| D1 | Value | B | 0.738 / 0.934 | 0.738 (1) / 0.934 (1) | 0.739 (1) / 0.937 (1) | 0.951 / 0.352 |
| D1 | Value | I | 0.726 / 0.933 | 0.726 (1) / 0.933 (1) | 0.728 (1) / 0.937 (1) | 0.955 / 0.384 |
| D1 | Value | S | 0.780 / 0.923 | 0.780 (1) / 0.923 (1) | 0.785 (1) / 0.923 (1) | 0.964 / 0.500 |
| D1 | Value | H | 0.678 / 0.916 | 0.678 (1) / 0.916 (1) | 0.647 (2) / 0.906 (1) | 0.908 / 0.400 |
| D2 | Input | Q | 0.335 / 0.457 / 0.460 | 0.412 (1) / 0.533 (1) / 0.534 (1) | 0.422 (1) / 0.535 (1) / 0.537 (1) | 0.577 / 0.831 |
| D2 | Input | B | 0.365 / 0.390 / 0.390 | 0.432 (1) / 0.438 (1) / 0.438 (1) | 0.466 (1) / 0.478 (1) / 0.477 (1) | 0.564 / 0.705 |
| D2 | Input | I | 0.359 / 0.410 / 0.412 | 0.430 (1) / 0.467 (1) / 0.468 (1) | 0.463 (1) / 0.504 (1) / 0.505 (1) | 0.524 / 0.741 |
| D2 | Input | S | 0.289 / 0.324 / 0.324 | 0.385 (1) / 0.398 (1) / 0.397 (1) | 0.379 (1) / 0.389 (1) / 0.386 (1) | 0.419 / 0.686 |
| D2 | Input | H | 0.463 / 0.706 / 0.712 | -0.028 (26) / 0.370 (14) / 0.379 (14) | -0.011 (27) / 0.374 (12) / 0.383 (12) | 0.510 / 0.561 |
| D2 | Number | Q | 0.413 / 0.502 / 0.504 | 0.497 (1) / 0.577 (1) / 0.578 (1) | 0.504 (1) / 0.582 (1) / 0.583 (1) | 0.653 / 0.878 |
| D2 | Number | B | 0.602 / 0.684 / 0.685 | 0.716 (1) / 0.785 (1) / 0.785 (1) | 0.716 (1) / 0.787 (1) / 0.787 (1) | 0.899 / 0.943 |
| D2 | Number | I | 0.581 / 0.678 / 0.681 | 0.706 (1) / 0.793 (1) / 0.793 (1) | 0.704 (1) / 0.791 (1) / 0.791 (1) | 0.905 / 0.955 |
| D2 | Number | S | 0.344 / 0.422 / 0.423 | 0.447 (1) / 0.512 (1) / 0.512 (1) | 0.447 (1) / 0.504 (1) / 0.504 (1) | 0.509 / 0.771 |
| D2 | Number | H | 0.468 / 0.708 / 0.713 | -0.041 (31) / 0.349 (14) / 0.359 (14) | -0.019 (29) / 0.352 (13) / 0.361 (14) | 0.554 / 0.605 |
| D2 | Value | Q | 0.350 / 0.472 / 0.475 | 0.419 (1) / 0.539 (1) / 0.541 (1) | 0.429 (1) / 0.547 (1) / 0.549 (1) | 0.602 / 0.850 |
| D2 | Value | B | 0.562 / 0.600 / 0.600 | 0.633 (1) / 0.655 (1) / 0.653 (1) | 0.639 (1) / 0.667 (1) / 0.666 (1) | 0.915 / 0.952 |
| D2 | Value | I | 0.533 / 0.603 / 0.604 | 0.612 (1) / 0.672 (1) / 0.672 (1) | 0.620 (1) / 0.688 (1) / 0.688 (1) | 0.901 / 0.938 |
| D2 | Value | S | 0.312 / 0.371 / 0.372 | 0.404 (1) / 0.447 (1) / 0.446 (1) | 0.404 (1) / 0.431 (1) / 0.430 (1) | 0.473 / 0.710 |
| D2 | Value | H | 0.499 / 0.737 / 0.742 | -0.034 (23) / 0.371 (12) / 0.382 (12) | -0.029 (23) / 0.387 (11) / 0.397 (11) | 0.632 / 0.760 |
| D3 | Input | Q | 0.219 / 0.339 / 0.339 | 0.319 (3) / 0.448 (6) / 0.448 (6) | 0.313 (3) / 0.446 (7) / 0.446 (7) | 0.136 / 0.370 |
| D3 | Input | B | 0.248 / 0.315 / 0.315 | 0.325 (2) / 0.416 (6) / 0.416 (6) | 0.325 (2) / 0.409 (6) / 0.409 (6) | 0.259 / 0.360 |
| D3 | Input | I | 0.276 / 0.330 / 0.330 | 0.353 (1) / 0.420 (7) / 0.420 (7) | 0.351 (1) / 0.421 (9) / 0.421 (9) | 0.233 / 0.360 |
| D3 | Input | S | 0.235 / 0.344 / 0.344 | 0.361 (2) / 0.511 (2) / 0.511 (2) | 0.362 (2) / 0.499 (2) / 0.499 (2) | 0.294 / 0.519 |
| D3 | Input | H | 0.010 / -0.015 / -0.015 | 0.145 (109) / -0.191 (375) / -0.191 (375) | 0.218 (62) / -0.069 (290) / -0.069 (290) | 0.220 / 0.039 |
| D3 | Number | Q | 0.352 / 0.451 / 0.451 | 0.449 (1) / 0.562 (2) / 0.562 (2) | 0.444 (1) / 0.560 (2) / 0.560 (2) | 0.393 / 0.746 |
| D3 | Number | B | 0.452 / 0.542 / 0.542 | 0.548 (1) / 0.662 (1) / 0.662 (1) | 0.544 (1) / 0.639 (1) / 0.639 (1) | 0.503 / 0.745 |
| D3 | Number | I | 0.453 / 0.528 / 0.528 | 0.560 (1) / 0.659 (1) / 0.659 (1) | 0.561 (1) / 0.638 (1) / 0.638 (1) | 0.588 / 0.746 |
| D3 | Number | S | 0.306 / 0.271 / 0.271 | 0.419 (1) / 0.377 (23) / 0.377 (23) | 0.414 (1) / 0.388 (19) / 0.388 (19) | 0.214 / 0.527 |
| D3 | Number | H | 0.069 / 0.049 / 0.049 | 0.231 (51) / -0.086 (296) / -0.086 (296) | 0.307 (31) / 0.027 (230) / 0.027 (230) | 0.164 / 0.122 |
| D3 | Value | Q | 0.281 / 0.390 / 0.390 | 0.356 (4) / 0.467 (8) / 0.467 (8) | 0.357 (4) / 0.469 (8) / 0.469 (8) | 0.276 / 0.635 |
| D3 | Value | B | 0.340 / 0.498 / 0.498 | 0.385 (2) / 0.562 (3) / 0.562 (3) | 0.389 (1) / 0.558 (3) / 0.558 (3) | 0.398 / 0.650 |
| D3 | Value | I | 0.355 / 0.515 / 0.515 | 0.395 (1) / 0.580 (2) / 0.580 (2) | 0.396 (1) / 0.577 (2) / 0.577 (2) | 0.389 / 0.645 |
| D3 | Value | S | 0.218 / 0.235 / 0.235 | 0.354 (4) / 0.376 (23) / 0.376 (23) | 0.364 (1) / 0.396 (13) / 0.396 (13) | 0.382 / 0.494 |
| D3 | Value | H | 0.022 / -0.009 / -0.009 | 0.149 (113) / -0.172 (368) / -0.172 (368) | 0.259 (43) / -0.006 (256) / -0.006 (256) | 0.143 / 0.106 |

### Cross-family alignment by frame

Triples give CKA / Mantel / Procrustes R². Parenthesized triples are the respective upper p numerators over 501.

| Panel | Pair | Input | Number | Value |
| --- | --- | --- | --- | --- |
| D1 | QS | 0.9761 / 0.9395 / 0.9158 (1/1/1) | 0.9771 / 0.9319 / 0.9224 (1/1/1) | 0.9772 / 0.9300 / 0.9151 (1/1/1) |
| D1 | QH | 0.9408 / 0.8606 / 0.8645 (1/1/1) | 0.9179 / 0.8585 / 0.8653 (1/1/1) | 0.9393 / 0.8728 / 0.8765 (1/1/1) |
| D1 | BS | 0.9815 / 0.9395 / 0.9517 (1/1/1) | 0.9709 / 0.9459 / 0.9466 (1/1/1) | 0.9772 / 0.9448 / 0.9485 (1/1/1) |
| D1 | BH | 0.9487 / 0.8591 / 0.8591 (1/1/1) | 0.9092 / 0.8657 / 0.8591 (1/1/1) | 0.9465 / 0.8836 / 0.8802 (1/1/1) |
| D1 | IS | 0.9830 / 0.9483 / 0.9589 (1/1/1) | 0.9689 / 0.9363 / 0.9418 (1/1/1) | 0.9742 / 0.9393 / 0.9450 (1/1/1) |
| D1 | IH | 0.9508 / 0.8808 / 0.8766 (1/1/1) | 0.9122 / 0.8779 / 0.8673 (1/1/1) | 0.9489 / 0.8891 / 0.8903 (1/1/1) |
| D1 | SH | 0.9500 / 0.8800 / 0.8904 (1/1/1) | 0.9340 / 0.8611 / 0.8668 (1/1/1) | 0.9524 / 0.8491 / 0.8716 (1/1/1) |
| D2 | QS | 0.9422 / 0.8333 / 0.7810 (1/1/1) | 0.8971 / 0.8370 / 0.7208 (1/1/1) | 0.9339 / 0.8595 / 0.7517 (1/1/1) |
| D2 | QH | 0.6761 / 0.4274 / 0.2435 (1/2/1) | 0.6644 / 0.3961 / 0.2424 (1/5/1) | 0.6959 / 0.4432 / 0.2897 (1/1/1) |
| D2 | BS | 0.9254 / 0.7443 / 0.6147 (1/1/1) | 0.9116 / 0.7564 / 0.6407 (1/1/1) | 0.9217 / 0.8253 / 0.6112 (1/1/1) |
| D2 | BH | 0.6965 / 0.3707 / 0.3258 (1/1/1) | 0.7612 / 0.5155 / 0.3399 (1/1/1) | 0.7458 / 0.4473 / 0.3183 (1/1/1) |
| D2 | IS | 0.9260 / 0.7522 / 0.6273 (1/1/1) | 0.9268 / 0.7949 / 0.7183 (1/1/1) | 0.9246 / 0.8377 / 0.6286 (1/1/1) |
| D2 | IH | 0.7042 / 0.4051 / 0.3373 (1/1/1) | 0.7721 / 0.5245 / 0.3706 (1/1/1) | 0.7514 / 0.4936 / 0.3536 (1/1/1) |
| D2 | SH | 0.6403 / 0.2944 / 0.1007 (1/7/7) | 0.6960 / 0.3686 / 0.2673 (1/1/1) | 0.6712 / 0.3424 / 0.2188 (1/2/2) |

