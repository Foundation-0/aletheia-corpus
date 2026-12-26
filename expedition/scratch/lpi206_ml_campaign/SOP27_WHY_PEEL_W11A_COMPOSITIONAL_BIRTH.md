# W11-A · A shared sum curve appears before reliable arithmetic

LPI-210 · SOP-25 × SOP-27 · Peel 4 · 20 December 2026 · [Probe](scripts/probe_w11a_compositional_birth.py) · [Results](w11a_results.json) · [Receipt](RECEIPT_W11A.md)

**The readout starts at one point. The first attention write creates a cross-family pattern.** ADD sum centroids already match across all seven pairs at y₀ with PC3 R² 0.724–0.979 and upper p ≤ 2/501. Yet the simplest control, concatenating the two static operand rows and averaging by sum, reaches **0.971–0.996, all p = 1/501**. The transformer must move information to the readout. The analyst can create the shared curve by grouping the resulting operand information.

**The strongest evidence for something beyond an additive operand mixture is model-specific.** At Exit, adding sum indicators to a categorical operand model explains another 15.33% of total variance in B and 13.71% in I, versus 0.32% in H. Even so, centered ADD↔SUB cosine never reaches 0.21 at Exit. A common answer point across operators is unsupported.

**The answer boundary matters.** No model selects the immediate bare answer as the vocabulary winner on any disjoint item. Q/B/I/S choose a space on all 36 ADD prompts. The separate whitespace test below measures the next digit under that formatting choice. All intervention results retain the original equals-sign boundary.

**Removing negative opposition has real effects with mixed signs.** All-layer deletion reduces ADD digit log probability by 0.339 and 0.362 nats in B and I, versus 0.116 and 0.061 under equal-length orthogonal edits. S instead improves by 0.005. Neither universal sharpening nor universal irrelevance survives.

## T1 · What the constant token eliminates

At the readout, every row in a panel starts as the same vector w. Centering gives (I − 11ᵀ/n)1wᵀ = 0. Rank, variance and all distances are exactly zero. **The recorded 0 for lookup R² is a sentinel.** Normalizing this cloud would divide by zero. There is no cosine, principal angle or permutation p to estimate there. A constant digit forecast can still guess the most frequent sum. A constant expectation makes its correlation undefined.

Only a contextual operation can create readout differences here. At y₀, the incoming readout and position are constant within each panel, so all variation comes from attention. Earlier tokens still have their learned embeddings. The construction blocks direct lookup at the chosen location and literal target copying on disjoint items. It leaves operand identity, frequency, order, mixtures and learned associations available.

| Model | Snapshot or local release | Calls | Middle inclusive | Bare digit IDs 0–9 | Final space + = | Final space + is |
|---|---|---:|---|---|---:|---:|
| Q · Qwen2.5-0.5B | `060db6499f32faf8b98477b0a26969ef7d8b9987` | 24 | 4–19 | 15–24 | 284 | 374 |
| B · Qwen2.5-1.5B | `8faed761d45a263340a0528343f099c05c9a4323` | 28 | 4–23 | 15–24 | 284 | 374 |
| I · Qwen2.5-1.5B-Instruct | `989aa7980e4cf806f80c7fef2b1adb7bc71aa306` | 28 | 4–23 | 15–24 | 284 | 374 |
| S · SmolLM2-360M | `f8027fd0eaeea54caa13c31d31b9fdc459c38b49` | 32 | 5–26 | 32–41 | 446 | 314 |
| H · Hone-0-v2-600Cell-Muon-125M | local SHA-256 `86e87d00da339c50bf94d214690f0bdeff06d6d18e14a5eac7709ac8cb1e7e73` | 12 | 2–9 | 17–26 | 717 | 258 |

No BOS, chat formatting or trailing whitespace. The audit tests every prompt with every appended bare digit. The continuation is always exactly one extra ID. A space followed by a digit is [220, bare] for Q/B/I and [216, bare] for S. H uses the single IDs 1403, 286, 340, 559, 681, 699, 837, 910, 983, 994 in digit order. This distinction changes which static cloud reproduces [W10-A](SOP27_WHY_PEEL_W10A_SPECTRAL_LAPLACIAN.md). Compare bare with BareD1 and framed with InputD1. Full token sequences are in `models.M.tokens`.

All five have `tie_word_embeddings=true`. Each file omits the separate `lm_head.weight` key. The offline decoder resolves the alias to the input tensor, with shared storage, equality and L∞ difference 0 for each. This checks the configured inference mapping. There are no two independent serialized tensors to compare. All bare scores and alignments therefore apply identically to W_embed and W_unembed.

**Scoring.** For centered, unit Frobenius clouds X,Y, W10-A's R² = 2‖XᵀY‖* − 1 follows by minimizing squared error over orthogonal maps after zero padding. Negative scores are possible. PC3 uses the leading three variance-weighted PCA scores and full uses the entire cloud up to numerical rank. Fits are in-sample. A p numerator counts identity plus 500 fixed right-label permutations at or above the observed PC3 score within 10⁻¹². Divide by 501. PCG64 uses 2101101 + item count. These are exact Monte Carlo counts, with no claim of exhaustive enumeration, independence across pairs or correction for searches over depth. A small p tests label matching only.


## Q0 · Static and passive baselines

| Pair | Bare-PC3 | Bare-full | p-num | Input-W | Input-mid | Input-Exit | Echo-PC3 | Echo-p-num |
|---|---|---|---|---|---|---|---|---|
| BH | 0.4123 | 0.9427 | 7 | 0.8132 | 0.8591 | 0.7489 | 0.9790 | 1 |
| BS | 0.9764 | 0.9788 | 1 | 0.9764 | 0.9517 | 0.8643 | 0.9962 | 1 |
| IH | 0.4119 | 0.9426 | 7 | 0.8131 | 0.8766 | 0.7811 | 0.9790 | 1 |
| IS | 0.9767 | 0.9788 | 1 | 0.9767 | 0.9589 | 0.8826 | 0.9962 | 1 |
| QH | 0.4255 | 0.9487 | 5 | 0.8868 | 0.8645 | 0.8059 | 0.9830 | 1 |
| QS | 0.9887 | 0.9909 | 1 | 0.9887 | 0.9158 | 0.9476 | 0.9955 | 1 |
| SH | 0.4606 | 0.9342 | 4 | 0.8864 | 0.8904 | 0.7640 | 0.9714 | 1 |

The framed range .8131–.9887 reproduces the W10-A observation. For bare digits every H pairing drops below .47 in PC3 despite full scores above .93. The three Qwen–Smol pairs are unchanged. The echo column uses only the operand rows, as derived below.


## T2 · Separating a surface pattern from value computation

The 54 ADD_EQ prompts cover every ordered `a + b =` with sum 1–9. Removing 18 zero-addend prompts leaves 36 ADD_DISJOINT items with k−1 realizations for each sum k = 2–9. The swap test pairs `1 + (k−1)` with `(k−1) + 1` for 3–9, excluding the identical 1+1. SUB_DISJOINT uses `(k+1) - 1 =` for 2–8. Expressions in parentheses here stand for a substituted digit. No target character or corresponding bare or spaced digit ID occurs in the disjoint, After or Before prompts. SUB has one example per value and its first operand predicts the answer perfectly via a fixed offset. The independent strings `After (k−1) is` and `Before (k+1) is` cover 2–9 and 2–8. H splits “Before”, so the two relational panels differ in length there.

Accuracy and probabilities weight each prompt equally. Geometric transfer gives each common value equal weight. The logit lens applies the final RMSNorm and actual digit head to each y and h. Exit includes H's product-key memory mixture before final normalization. It is scored directly, without a second norm. ρ is Spearman between the simplex expectation and k. Pearson is saved too. Vocabulary rank is 1 plus the count of strictly higher logits. Top-1 uses argmax. P₁₀ conditions on ten immediate bare digits and Pᵥ uses the whole vocabulary. A model can anticipate a space or a different continuation. These probes do not measure free generation.


## Q1 · Immediate answer at Exit

| Model | Panel | Digit-top1 | % | Mean-P₁₀ | ρ | Vocab-top1 | Mean-Pᵥ | Mean-rank |
|---|---|---|---|---|---|---|---|---|
| Q | ADD | 0/36 | 0.0000 | 0.0796 | 0.3702 | 0/36 | 3.29e-05 | 98.2500 |
| Q | SUB | 0/7 | 0.0000 | 0.0850 | 0.9286 | 0/7 | 5.63e-06 | 170.7143 |
| B | ADD | 2/36 | 5.5556 | 0.1212 | -0.2459 | 0/36 | 0.000329 | 45.7222 |
| B | SUB | 4/7 | 57.1429 | 0.2015 | 0.8571 | 0/7 | 0.000156 | 48.1429 |
| I | ADD | 2/36 | 5.5556 | 0.1302 | -0.1628 | 0/36 | 0.000611 | 26.1111 |
| I | SUB | 5/7 | 71.4286 | 0.2650 | 0.8929 | 0/7 | 0.00051 | 15.0000 |
| S | ADD | 0/36 | 0.0000 | 0.0711 | 0.4984 | 0/36 | 0.000616 | 41.3889 |
| S | SUB | 0/7 | 0.0000 | 0.0766 | 0.7857 | 0/7 | 0.000545 | 46.0000 |
| H | ADD | 1/36 | 2.7778 | 0.0889 | 0.6855 | 0/36 | 0.000238 | 114.2500 |
| H | SUB | 1/7 | 14.2857 | 0.1263 | 0.3929 | 0/7 | 4.98e-05 | 203.0000 |

## Additional realizations

| Model | ADD_EQ | Zero-addend | After | Before | Swap-cos | After↔Before-cos |
|---|---|---|---|---|---|---|
| Q | 2/54 | 2/18 | 0/8 | 0/7 | 0.5216 | 0.1593 |
| B | 4/54 | 2/18 | 0/8 | 0/7 | 0.5989 | 0.0122 |
| I | 4/54 | 2/18 | 0/8 | 0/7 | 0.5748 | -0.0077 |
| S | 2/54 | 2/18 | 0/8 | 0/7 | 0.3840 | 0.3449 |
| H | 4/54 | 3/18 | 1/8 | 0/7 | 0.0809 | 0.0484 |

Additional hit counts use the ten-digit simplex. Both transfer columns are centered Exit cosines. The swap score is lower for H than for the Qwen models, even though the addends are identical after sorting. After and Before transfer is weak and all five miss every Before answer.


### How to read the variance and transfer tables

For 36 centered rows X, each R² is ‖P X‖²_F / ‖X‖²_F. Sum, a and b project onto separate centered indicator columns. Linear-ab uses numeric [a,b]. Categorical-ab uses both sets of indicators together, allowing arbitrary additive per-digit vectors. Unique-sum adds sum indicators to the latter fit and reports the increment in total explained fraction. The ratio used later is Sum / Categorical-ab. The fits share signal and must not be added. The linear sum lies exactly in the operand span. Even the incremental fit can capture interactions unrelated to arithmetic.

Partial correlations residualize both ranked Euclidean and ranked target distances on ranked |Δa| and |Δb| with an intercept, then correlate residuals. Targets are |Δk| and |Δlog(1+k)|. The 630 edges share endpoints. There is no independent-edge significance test. The Echo control concatenates the two bare table rows. Its sum-k centroid equals [μₖ, μₖ] where μₖ averages rows 1 through k−1. Neighboring sums share nearly all those rows. A smooth curve can therefore arise solely from the analyst's grouping. Echo uses no attention or addition circuit.

ADD↔SUB compares centroids for 2–8. Raw cosine averages seven individual cosines. Centered cosine takes a single normalized Frobenius inner product after subtracting each cloud's own mean. A common final-token baseline can inflate the raw statistic. Even perfect centered cosine permits a scale and translation. Neither score certifies identical points.


## Q2 · Value and operand separation

| Model | Stage | Sum | a | b | Linear-ab | Categorical-ab | Unique-sum | Partial-k | Partial-log |
|---|---|---|---|---|---|---|---|---|---|
| Q | Echo | 0.1085 | 0.5543 | 0.5543 | 0.2816 | 1.0000 | 0.0000 | -0.0451 | 0.0091 |
| Q | y₀ | 0.1457 | 0.1610 | 0.9753 | 0.3890 | 0.9998 | 0.0001 | 0.1348 | 0.1866 |
| Q | Middle | 0.2418 | 0.5324 | 0.4337 | 0.3692 | 0.9073 | 0.0433 | 0.3694 | 0.4359 |
| Q | Exit | 0.2863 | 0.6936 | 0.2409 | 0.3596 | 0.9205 | 0.0337 | 0.3389 | 0.3544 |
| B | Echo | 0.1041 | 0.5521 | 0.5521 | 0.2668 | 1.0000 | 0.0000 | -0.1658 | -0.1596 |
| B | y₀ | 0.1367 | 0.1541 | 0.9358 | 0.2704 | 1.0000 | 0.0000 | 0.1914 | 0.2368 |
| B | Middle | 0.2491 | 0.4112 | 0.4698 | 0.3626 | 0.8057 | 0.1167 | 0.2875 | 0.3644 |
| B | Exit | 0.2763 | 0.4041 | 0.3921 | 0.2430 | 0.7670 | 0.1533 | 0.3217 | 0.3552 |
| I | Echo | 0.1041 | 0.5521 | 0.5521 | 0.2670 | 1.0000 | 0.0000 | -0.1662 | -0.1594 |
| I | y₀ | 0.1381 | 0.1592 | 0.9300 | 0.2700 | 1.0000 | 0.0000 | 0.1895 | 0.2335 |
| I | Middle | 0.2317 | 0.4285 | 0.4705 | 0.3629 | 0.8133 | 0.1091 | 0.2692 | 0.3501 |
| I | Exit | 0.2710 | 0.4585 | 0.3640 | 0.2567 | 0.7872 | 0.1371 | 0.3398 | 0.3772 |
| S | Echo | 0.1249 | 0.5624 | 0.5624 | 0.3563 | 1.0000 | 0.0000 | 0.0535 | 0.1170 |
| S | y₀ | 0.2482 | 0.3645 | 0.6517 | 0.1367 | 0.9339 | 0.0400 | 0.1222 | 0.1293 |
| S | Middle | 0.2342 | 0.5361 | 0.5258 | 0.5368 | 0.9506 | 0.0218 | 0.3301 | 0.3901 |
| S | Exit | 0.2849 | 0.4711 | 0.5411 | 0.5198 | 0.9467 | 0.0219 | 0.4449 | 0.4925 |
| H | Echo | 0.0886 | 0.5443 | 0.5443 | 0.2112 | 1.0000 | 0.0000 | -0.0722 | -0.0561 |
| H | y₀ | 0.1100 | 0.1888 | 0.9073 | 0.2828 | 0.9941 | 0.0020 | 0.0208 | 0.0201 |
| H | Middle | 0.1237 | 0.4658 | 0.6179 | 0.3051 | 0.9906 | 0.0032 | 0.0745 | 0.1030 |
| H | Exit | 0.1315 | 0.6271 | 0.4352 | 0.2798 | 0.9904 | 0.0032 | 0.1398 | 0.1716 |

## Does ADD meet SUB?

| Model | Stage | ADD-hits | ρ | PC3 | Full | Centered-cos | Raw-cos |
|---|---|---|---|---|---|---|---|
| Q | y0 | 0 | 0.0703 | 0.5330 | 0.5840 | -0.0837 | 0.9945 |
| Q | h0 | 7 | -0.0963 | 0.6953 | 0.7456 | -0.2726 | 0.9930 |
| Q | h11 | 4 | 0.7762 | 0.7668 | 0.8110 | 0.0120 | 0.9646 |
| Q | h23 | 0 | 0.3702 | 0.7887 | 0.8490 | 0.0542 | 0.9819 |
| Q | Exit | 0 | 0.3702 | 0.7618 | 0.8237 | 0.1283 | 0.9869 |
| B | y0 | 0 | 0.2274 | 0.6278 | 0.5965 | -0.0324 | 0.9733 |
| B | h0 | 0 | 0.3387 | 0.6466 | 0.6197 | 0.0234 | 0.9731 |
| B | h13 | 0 | 0.1575 | 0.7516 | 0.7498 | 0.0757 | 0.9483 |
| B | h27 | 2 | -0.2459 | 0.5518 | 0.6577 | 0.1513 | 0.9776 |
| B | Exit | 2 | -0.2459 | 0.4942 | 0.6105 | 0.1484 | 0.9823 |
| I | y0 | 0 | 0.2311 | 0.6194 | 0.5936 | -0.0362 | 0.9722 |
| I | h0 | 3 | 0.3360 | 0.6217 | 0.6104 | 0.0125 | 0.9720 |
| I | h13 | 0 | 0.1530 | 0.7798 | 0.7675 | 0.0710 | 0.9528 |
| I | h27 | 2 | -0.1628 | 0.5405 | 0.6843 | 0.1395 | 0.9728 |
| I | Exit | 2 | -0.1628 | 0.5097 | 0.6461 | 0.1372 | 0.9759 |
| S | y0 | 0 | 0.5621 | 0.1346 | 0.2066 | -0.2716 | 0.9984 |
| S | h0 | 7 | -0.3172 | 0.2594 | 0.2952 | -0.4800 | 0.9997 |
| S | h15 | 8 | 0.2495 | 0.7733 | 0.7903 | 0.2136 | 0.9718 |
| S | h31 | 0 | 0.4984 | 0.7392 | 0.7653 | 0.3036 | 0.9857 |
| S | Exit | 0 | 0.4984 | 0.7832 | 0.8071 | 0.2052 | 0.9891 |
| H | y0 | 3 | 0.5122 | 0.2789 | 0.5343 | 0.0174 | 0.9691 |
| H | h0 | 2 | 0.5450 | 0.2725 | 0.5357 | 0.0204 | 0.9700 |
| H | h5 | 2 | 0.6258 | 0.5251 | 0.6023 | 0.0826 | 0.8414 |
| H | h11 | 1 | 0.6843 | 0.5364 | 0.6229 | 0.0722 | 0.8114 |
| H | Exit | 1 | 0.6855 | 0.5324 | 0.6233 | 0.0623 | 0.8130 |

Across all y, h and Exit, maximum centered ADD↔SUB cosine occurs at Q h6 (.1566), B y27 (.2171), I y27 (.2220), S h28 (.3604) and H h6 (.0910). Raw agreement near one can coexist with negative centered alignment, as in S h0. The largest partial rank correlation at Exit belongs to S despite zero immediate ADD hits.


### Post hoc whitespace control · The strongest behavioral split

On ADD the actual vocabulary winners were space 36/36 for each of Q/B/I/S. H chose space-prefixed 0 on 34 prompts and space-prefixed 1 on two. The [control probe](scripts/probe_w11a_space_control.py) tests the exact continuation “ space + digit” on the same 43 disjoint items. For Q/B/I/S it supplies the space token and scores the following bare digit. For H it keeps the equals readout and scores the single fused token. The readout is constant within each tokenizer, with variance zero at lookup. This is conditional scoring. No probability for a supplied space is multiplied in. Both simplex and vocabulary winners give the same counts in this table.

| Model | ADD hits | ADD % | SUB hits | SUB % | Mean ADD Pᵥ | Sum R² | Unique sum | ADD↔SUB cos | Static cos |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Q | 19/36 | 52.78 | 1/7 | 14.29 | .2807 | .2786 | .1162 | .1808 | .2231 |
| B | 34/36 | 94.44 | 7/7 | 100 | .4401 | .4599 | .2997 | .3814 | .2475 |
| I | 35/36 | 97.22 | 7/7 | 100 | .5253 | .4594 | .3177 | .4291 | .2596 |
| S | 3/36 | 8.33 | 0/7 | 0 | .1037 | .1374 | .0172 | .1439 | .1146 |
| H | 0/36 | 0 | 0/7 | 0 | .0564 | .1315 | .0032 | .0623 | .0965 |

Here geometry is at the control's Exit. Static cosine uses the answer IDs for this version, including the fused rows in H. The [control JSON](w11a_space_control.json) includes h trajectories. **Unique sum orders the five models exactly as ADD accuracy does on this control.** In B and I, moving one position forward roughly doubles that increment and raises centered transfer from .1484/.1372 to .3814/.4291. H and S remain low. This is an exploratory five-checkpoint association with shared model ancestry, differing tokenization and a changed position. The intervention below concerns the original readout only.


### When does cross-family shape appear?

The grid interpolates h vectors at j(L−1)/10 before centering and PCA. Thus d = 0 denotes h₀, separately from raw lookup and y₀. Middle integrates scores over each pair's common middle quantile cells using W10-A weights and one permutation per draw across all cells. Parentheses give p numerators. Peak is the largest of 11 h scores, descriptive and selected on the same data.

| Mean PC3 across 7 pairs | y₀ | h₀ | d=.1 | d=.2 | d=.5 | Last h | Middle | Exit |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| ADD | .8502 | .7012 | .9659 | .9607 | .9207 | .8794 | .9177 | .8903 |
| SUB | .3364 | .3053 | .7150 | .8210 | .6759 | .4769 | .6829 | .4236 |
| Passive Input | .7926 | .8439 | .9059 | .9085 | .9351 | .8693 | .9024 | .8278 |

The mean h-grid peak comes at .1 for ADD, .2 for SUB and .5 for passive Input. Peak depths differ across pairs. SUB has zero nominal upper-tail passes at y₀, seven in the middle and two at Exit. The BH SUB Exit contrast is particularly sensitive to dimension choice, with PC3 0.257 and full 0.900. ADD's strong middle resemblance is comparable in size to W10-A passive digit alignment. These panels differ in item count, sampling and averaging, and their R² levels alone cannot identify a common code.


## ADD_DISJOINT

| Pair | y₀ | h₀ | Middle | Peak-d | Peak-h | Exit | Full-Exit |
|---|---|---|---|---|---|---|---|
| BH | 0.9793 (1) | 0.9769 (1) | 0.8891 (1) | 0.0000 | 0.9769 (1) | 0.8533 (1) | 0.8869 |
| BS | 0.7707 (1) | 0.5273 (24) | 0.8825 (1) | 0.1000 | 0.9916 (1) | 0.8255 (1) | 0.8288 |
| IH | 0.9792 (1) | 0.9793 (1) | 0.8906 (1) | 0.0000 | 0.9793 (1) | 0.8666 (1) | 0.8937 |
| IS | 0.7712 (1) | 0.5255 (24) | 0.8795 (1) | 0.1000 | 0.9917 (1) | 0.8367 (1) | 0.8307 |
| QH | 0.9545 (1) | 0.9570 (1) | 0.9664 (1) | 0.4000 | 0.9798 (1) | 0.9490 (1) | 0.9476 |
| QS | 0.7727 (2) | 0.4805 (32) | 0.9410 (1) | 0.1000 | 0.9920 (1) | 0.9177 (1) | 0.9208 |
| SH | 0.7237 (2) | 0.4616 (19) | 0.9747 (1) | 0.5000 | 0.9846 (1) | 0.9833 (1) | 0.9777 |

## SUB_DISJOINT

| Pair | y₀ | h₀ | Middle | Peak-d | Peak-h | Exit | Full-Exit |
|---|---|---|---|---|---|---|---|
| BH | 0.3628 (106) | 0.1853 (309) | 0.5847 (6) | 0.2000 | 0.7808 (3) | 0.2567 (243) | 0.9004 |
| BS | 0.4775 (31) | 0.4506 (48) | 0.7698 (2) | 0.2000 | 0.9011 (1) | 0.3224 (77) | 0.6757 |
| IH | 0.3432 (126) | 0.1766 (315) | 0.5625 (6) | 0.8000 | 0.7680 (2) | 0.2622 (239) | 0.9049 |
| IS | 0.4753 (30) | 0.4500 (45) | 0.7519 (2) | 0.2000 | 0.8827 (1) | 0.3245 (80) | 0.6703 |
| QH | 0.1880 (222) | 0.1321 (151) | 0.6193 (5) | 0.1000 | 0.6977 (2) | 0.6605 (2) | 0.7587 |
| QS | 0.2041 (146) | 0.3801 (59) | 0.8457 (1) | 0.2000 | 0.8869 (1) | 0.8241 (1) | 0.9041 |
| SH | 0.3036 (146) | 0.3620 (55) | 0.6462 (3) | 0.2000 | 0.8711 (1) | 0.3148 (80) | 0.6974 |


## Q3 · Do the sum centroids occupy the digit subspace?

| Model | Stage | PC3 | Full | Direct-cos | Top3-overlap | Input-PC3 | Input-cos |
|---|---|---|---|---|---|---|---|
| Q | y0 | 0.7752 | 0.5067 | 0.0111 | 0.0044 | 0.7644 | 0.0060 |
| Q | h0 | 0.7795 | 0.5158 | 0.0017 | 0.0027 | 0.6482 | -0.0131 |
| Q | h11 | 0.7941 | 0.6167 | 0.0264 | 0.0036 | 0.7538 | -0.0258 |
| Q | h21 | 0.8677 | 0.6470 | 0.0948 | 0.0125 | 0.4555 | 0.0145 |
| Q | h22 | 0.8709 | 0.6540 | 0.0720 | 0.0076 | 0.2837 | 0.0061 |
| Q | h23 | 0.8729 | 0.6514 | 0.0219 | 0.0012 | 0.5051 | 0.0308 |
| Q | Exit | 0.8731 | 0.6428 | 0.0240 | 0.0011 | 0.4534 | 0.1076 |
| B | y0 | 0.7190 | 0.6018 | -0.0021 | 0.0011 | 0.7067 | -0.0053 |
| B | h0 | 0.7088 | 0.5588 | 0.0005 | 0.0011 | 0.6548 | -0.0101 |
| B | h13 | 0.4832 | 0.4825 | 0.0068 | 0.0010 | 0.5867 | 0.0446 |
| B | h25 | 0.5281 | 0.6922 | 0.2237 | 0.0345 | 0.4707 | 0.0241 |
| B | h26 | 0.5228 | 0.7050 | 0.2625 | 0.0441 | 0.4925 | 0.0170 |
| B | h27 | 0.5492 | 0.6901 | 0.1667 | 0.0192 | 0.5490 | 0.0176 |
| B | Exit | 0.5327 | 0.6673 | 0.1447 | 0.0144 | 0.4657 | 0.0406 |
| I | y0 | 0.7254 | 0.6024 | -0.0020 | 0.0010 | 0.7095 | -0.0054 |
| I | h0 | 0.7190 | 0.5653 | -0.0016 | 0.0013 | 0.6575 | -0.0098 |
| I | h13 | 0.4930 | 0.4969 | 0.0075 | 0.0010 | 0.6136 | 0.0427 |
| I | h25 | 0.5254 | 0.7275 | 0.2229 | 0.0343 | 0.5403 | 0.0166 |
| I | h26 | 0.5150 | 0.7442 | 0.2597 | 0.0407 | 0.5606 | 0.0113 |
| I | h27 | 0.5389 | 0.7271 | 0.1544 | 0.0149 | 0.6058 | -0.0037 |
| I | Exit | 0.5466 | 0.7072 | 0.1417 | 0.0131 | 0.5650 | 0.0382 |
| S | y0 | 0.6972 | 0.5435 | 0.0459 | 0.0064 | 0.6908 | -0.0190 |
| S | h0 | 0.4593 | 0.3205 | -0.0627 | 0.0135 | 0.1984 | -0.0089 |
| S | h15 | 0.7799 | 0.5967 | 0.0143 | 0.0022 | 0.7059 | 0.0270 |
| S | h29 | 0.7539 | 0.5967 | 0.1106 | 0.0276 | 0.5777 | 0.0630 |
| S | h30 | 0.7565 | 0.5986 | 0.0950 | 0.0244 | 0.5821 | 0.0712 |
| S | h31 | 0.7540 | 0.5885 | 0.0316 | 0.0093 | 0.4846 | 0.0467 |
| S | Exit | 0.7759 | 0.6078 | 0.0470 | 0.0052 | 0.5078 | 0.0384 |
| H | y0 | 0.5367 | 0.5988 | 0.0200 | 0.0039 | 0.4969 | 0.0471 |
| H | h0 | 0.5376 | 0.6032 | 0.0262 | 0.0042 | 0.5548 | 0.0373 |
| H | h5 | 0.5302 | 0.5640 | 0.1051 | 0.0255 | 0.6576 | 0.0327 |
| H | h9 | 0.5343 | 0.5791 | 0.0904 | 0.0272 | 0.7705 | 0.0319 |
| H | h10 | 0.5278 | 0.5621 | 0.1042 | 0.0330 | 0.7824 | 0.0464 |
| H | h11 | 0.5289 | 0.5620 | 0.1020 | 0.0342 | 0.7942 | 0.0439 |
| H | Exit | 0.5253 | 0.5615 | 0.0996 | 0.0334 | 0.7989 | 0.0470 |


The first four score columns use static bare digits 2–9. Input compares against W10-A's passive digits at the same stage. Direct cosine is ⟨C₀,W₀⟩_F/(‖C₀‖_F‖W₀‖_F) on centered matrices. If U and V hold orthonormal top-three feature directions, overlap is ‖UᵀV‖²_F/3, the mean squared principal cosine. There is no alignment step in either measure. With isotropic random three-planes in width D the expected overlap is 3/D by symmetry. The actual weights need not be isotropic.

**Partial late alignment, with no common lock-in.** Direct cosine at y₀ is between −.0021 and .0459. Peaks over all y, h and Exit occur at Q y22 (.0988), B h26 (.2625), I h26 (.2597), S h27 (.1246) and H y10 (.1070). The largest observed overlap is .05755 at I y23. In B and I the cosine already exceeds .22 at h25 and drops after h26. Q has Exit PC3 .8731 alongside cosine .0240. H's alignment develops earlier than the last two calls. Neither an exactly orthogonal workspace nor a discrete shared final rotation follows. A weak component can still affect logits.


## Q4 · Signed gain and negative component

| Model | ADD | SUB | Input | Input5 | ADD⁻ | Input⁻ | All-ADD | All-Input |
|---|---|---|---|---|---|---|---|---|
| Q | -0.4316 | -0.4641 | -0.4593 | -0.4564 | -0.4316 | -0.4593 | -0.3566 | -0.3202 |
| B | -0.5650 | -0.5421 | -0.6663 | -0.6537 | -0.5652 | -0.6663 | -0.4204 | -0.5103 |
| I | -0.5803 | -0.5628 | -0.6827 | -0.6752 | -0.5803 | -0.6827 | -0.4427 | -0.5233 |
| S | -0.2213 | -0.2299 | -0.3065 | -0.3056 | -0.2268 | -0.3115 | -0.1237 | -0.1908 |
| H | -0.0116 | -0.0199 | -0.0263 | -0.0259 | -0.0194 | -0.0266 | -0.0075 | -0.0267 |


The first four columns average native g over middle calls and prompts. Input5 isolates `Input: 5`. Superscript minus averages min(0,g) including zeroes. The last two columns cover all calls. Middle ADD opposition is weaker than both passive references in all five models. Q reverses the signed ordering over all calls. Readout token, task and sequence length change together.

### T3 · Intervene at the actual readout

At a live call, y = x+a, m = f(y), b = f(x), g = ⟨m−b,a⟩/‖a‖² and q = min(0,g)a. The same post-attention RMSNorm and SwiGLU define both f evaluations. The edited state is y+m−q. Consequently ⟨m−b−q,a⟩ = max(g,0)‖a‖². This identifies a parallel response component, without isolating a neuron or training objective.

Single edits branch once at each middle call. Window edits repeat on the middle calls. All repeats from layer 0 through L−1. Only the last token is edited. Causality permits reusing all earlier prefix states. Every branch updates its own self key, value and residual through remaining blocks and the actual exit. The off branch recomputes g at each edited call. The paired orthogonal branch subtracts the same per-item length ‖q_off‖ along Gaussian noise projected perpendicular to its own current attention and renormalized. This keeps doses matched after the branches diverge. One seeded draw per model, layer and item is shared across schedules (2101101 + ASCII model key). Maximum relative length error 2.44×10⁻⁷ and absolute cosine 2.80×10⁻⁸. One direction per item cannot establish significance against random directions.

Changes below are edited minus native. Hits count digit-simplex winners. Single rows average the separate propagated runs, hence fractional hits. Δln₁₀ and Δlnᵥ are mean changes in natural log probability for the ten-digit simplex and full vocabulary. KL is mean native-to-edit divergence on the simplex, in nats. Full-vocabulary hit counts remain zero under every edit. Small displayed zeroes may be rounded.


## ADD_DISJOINT · Propagated effects

| Model | Scope | Off-hits | Δln₁₀ | Δlnᵥ | KL | Orth-hits | Δln₁₀ | Δlnᵥ | KL |
|---|---|---|---|---|---|---|---|---|---|
| Q | single | 0.0000 | 0.0011 | -0.0204 | 0.0006 | 0.0000 | -0.0013 | 0.0030 | 0.0005 |
| Q | window | 0.0000 | 0.0292 | 0.1126 | 0.0069 | 0.0000 | -0.0174 | 0.0033 | 0.0059 |
| Q | all | 0.0000 | -0.2603 | -0.9946 | 0.0367 | 0.0000 | -0.0262 | -0.0878 | 0.0127 |
| B | single | 2.0500 | -0.0207 | -0.0271 | 0.0016 | 2.1500 | -0.0108 | -0.0105 | 0.0030 |
| B | window | 1.0000 | -0.2662 | -0.4903 | 0.0248 | 4.0000 | -0.1181 | 0.0302 | 0.0430 |
| B | all | 1.0000 | -0.3390 | -0.7542 | 0.0271 | 3.0000 | -0.1158 | -0.0001 | 0.0417 |
| I | single | 2.0500 | -0.0146 | -0.0432 | 0.0022 | 2.2000 | -0.0053 | -0.0122 | 0.0045 |
| I | window | 1.0000 | -0.2357 | -0.7580 | 0.0283 | 6.0000 | -0.0851 | -0.1868 | 0.0811 |
| I | all | 1.0000 | -0.3622 | -1.1851 | 0.0338 | 7.0000 | -0.0613 | -0.1497 | 0.0822 |
| S | single | 0.0000 | -0.0001 | 0.0018 | 0.0002 | 0.0000 | -0.0011 | 0.0002 | 0.0001 |
| S | window | 0.0000 | -0.0041 | 0.0852 | 0.0011 | 0.0000 | -0.0237 | 0.0106 | 0.0030 |
| S | all | 0.0000 | 0.0053 | 0.6868 | 0.0023 | 0.0000 | -0.0237 | 0.0271 | 0.0037 |
| H | single | 1.0000 | -0.0001 | 0.0101 | 0.0000 | 1.0000 | 0.0001 | 0.0002 | 0.0000 |
| H | window | 1.0000 | -0.0008 | 0.0808 | 0.0000 | 1.0000 | 0.0006 | 0.0014 | 0.0000 |
| H | all | 1.0000 | -0.0035 | 0.1057 | 0.0000 | 1.0000 | 0.0005 | -0.0029 | 0.0000 |

## SUB_DISJOINT · Propagated effects

| Model | Scope | Off-hits | Δln₁₀ | Δlnᵥ | KL | Orth-hits | Δln₁₀ | Δlnᵥ | KL |
|---|---|---|---|---|---|---|---|---|---|
| Q | single | 0.0000 | 0.0025 | -0.0083 | 0.0009 | 0.0000 | -0.0022 | 0.0364 | 0.0009 |
| Q | window | 0.0000 | 0.0769 | 0.4325 | 0.0169 | 0.0000 | -0.0204 | 0.4657 | 0.0132 |
| Q | all | 0.0000 | -0.0824 | -0.6484 | 0.0248 | 0.0000 | -0.0150 | 0.5308 | 0.0175 |
| B | single | 2.8000 | -0.0353 | -0.0530 | 0.0035 | 3.2000 | -0.0289 | -0.0205 | 0.0047 |
| B | window | 2.0000 | -0.2945 | -0.8522 | 0.0217 | 1.0000 | -0.3925 | -0.2904 | 0.0522 |
| B | all | 2.0000 | -0.2956 | -0.9176 | 0.0208 | 1.0000 | -0.3992 | -0.3045 | 0.0512 |
| I | single | 4.8500 | -0.0396 | -0.0717 | 0.0053 | 4.8500 | -0.0520 | -0.0389 | 0.0099 |
| I | window | 2.0000 | -0.3852 | -1.2389 | 0.0439 | 3.0000 | -0.4478 | -0.1064 | 0.0976 |
| I | all | 2.0000 | -0.3963 | -1.4130 | 0.0468 | 2.0000 | -0.4827 | -0.2024 | 0.1003 |
| S | single | 0.0000 | -0.0012 | -0.0118 | 0.0002 | 0.0000 | -0.0012 | -0.0068 | 0.0002 |
| S | window | 0.0000 | -0.0514 | -0.1497 | 0.0036 | 0.0000 | -0.0300 | -0.1393 | 0.0040 |
| S | all | 0.0000 | -0.0768 | 0.3416 | 0.0044 | 0.0000 | -0.0226 | -0.1417 | 0.0062 |
| H | single | 1.0000 | 0.0002 | 0.0024 | 0.0000 | 1.0000 | -0.0003 | -0.0006 | 0.0000 |
| H | window | 1.0000 | 0.0018 | 0.0187 | 0.0000 | 1.0000 | -0.0025 | -0.0052 | 0.0000 |
| H | all | 1.0000 | 0.0002 | 0.0359 | 0.0000 | 1.0000 | -0.0073 | 0.0040 | 0.0000 |


## Cumulative geometry changes

| Model | Intervention | Mid-sum | Mid-ratio | Mid-cos | Exit-sum | Exit-ratio | Exit-cos |
|---|---|---|---|---|---|---|---|
| Q | window_cancel_off | -0.0167 | -0.0143 | -0.0074 | -0.0199 | -0.0090 | -0.0792 |
| Q | window_matched_orth | -0.0245 | 0.1195 | 0.0038 | -0.0649 | 0.0654 | -0.0844 |
| Q | all_cancel_off | -0.0087 | -0.0067 | -0.0204 | -0.0081 | 0.0027 | -0.0948 |
| Q | all_matched_orth | -0.0257 | 0.1264 | 0.0116 | -0.0741 | 0.0622 | -0.0746 |
| B | window_cancel_off | 0.0046 | 0.0122 | -0.0324 | -0.0353 | -0.0477 | -0.0969 |
| B | window_matched_orth | -0.0402 | 0.1105 | -0.0436 | -0.0681 | 0.0745 | -0.0518 |
| B | all_cancel_off | -0.0065 | -0.0072 | -0.0287 | -0.0540 | -0.0759 | -0.0881 |
| B | all_matched_orth | -0.0414 | 0.1147 | -0.0531 | -0.0590 | 0.0988 | -0.0560 |
| I | window_cancel_off | 0.0003 | 0.0046 | -0.0371 | -0.0467 | -0.0621 | -0.0865 |
| I | window_matched_orth | -0.0204 | 0.1534 | -0.0310 | -0.0452 | 0.1979 | 0.0147 |
| I | all_cancel_off | -0.0039 | -0.0044 | -0.0362 | -0.0581 | -0.0788 | -0.0953 |
| I | all_matched_orth | -0.0232 | 0.1487 | -0.0277 | -0.0543 | 0.1578 | -0.0011 |
| S | window_cancel_off | -0.0023 | -0.0017 | 0.0184 | 0.0098 | 0.0153 | -0.0186 |
| S | window_matched_orth | -0.0176 | 0.0439 | -0.1044 | -0.0404 | 0.0364 | -0.2983 |
| S | all_cancel_off | -0.0327 | -0.0335 | -0.0213 | 0.0417 | 0.0512 | 0.0952 |
| S | all_matched_orth | -0.0275 | 0.0881 | -0.1479 | -0.0698 | 0.0089 | -0.2398 |
| H | window_cancel_off | 0.0004 | 0.0004 | 0.0001 | 0.0001 | 0.0001 | 0.0005 |
| H | window_matched_orth | 0.0001 | 0.0006 | 0.0010 | -0.0006 | -0.0003 | -0.0028 |
| H | all_cancel_off | 0.0006 | 0.0006 | 0.0011 | 0.0003 | 0.0003 | 0.0008 |
| H | all_matched_orth | 0.0005 | 0.0013 | 0.0018 | -0.0005 | -0.0001 | -0.0030 |


Sum denotes the change in sum R². Ratio uses the categorical additive denominator at each call and cos is centered ADD↔SUB alignment. Middle averages over all middle h calls, including native ones before a single edit. Exact per-call scores, local changes at the single edited block and Exit changes are in `models.M.edits`.

**Local and propagated effects differ.** Mean immediate single-call Δsum under cancellation removal in Q/B/I/S/H is −.00288, −.00154, −.00066, −.00134 and +.00007. The matched values are −.01009, −.01755, −.01190, −.00151 and +.00009. After propagation, single-call ADD Δln₁₀ spans −.1100 to +.1004 in B and −.1181 to +.1230 in I. The sign depends even on which single call was edited.

**Cumulative changes separate the endpoints.** B and I lose one of two ADD hits under all-layer deletion. Matched orthogonal edits instead give 3 and 7 hits. On SUB, the orthogonal condition hurts simplex log probability more than deletion for both models. For Q, ADD Δln₁₀ changes from +.0292 in the window to −.2603 across all calls. All-layer removal reduces Exit sum R² for Q/B/I and increases it for S/H. Ratios can rise when the denominator collapses. For example, I's all-layer orthogonal control decreases Exit sum R² by .0543 while the ratio increases by .1578. A simple q-specific improvement rule misses these reversals. This is a causal comparison for the immediate readout. It does not test whether opposition is necessary for later generated digits.


## T4 · SOP-27 certificate ledger

Finite identities and counterexamples are the scope of certification. The five checkpoints span three families. B and I share ancestry, prompts reuse operands, and layers and model pairs are dependent. No training interventions or held-out map fits were performed.

| Claim | T1 check | T2 swap | T3 test or deduction | T4 verdict |
|---|---|---|---|---|
| Static variation at the constant readout is impossible | Same ID and length within each panel | All tokenizers and both operators | Centering annihilates identical rows and variation appears at y₀ | CERTIFIED_BEDROCK for this readout |
| The output table independently supplies another geometry | File keys and exact tie flags | Bare versus framed H | Shared tensor makes all corresponding bare scores equal | FALSE_BEDROCK_SUSPECT for independence |
| Grouping by sum alone can produce a high cross-family score | 36 ordered positive pairs | Replace the entire network by two copied table rows | Nested-prefix centroid identity, seven echo scores above .97 | CERTIFIED_BEDROCK as a finite counterexample |
| High ADD shape alignment proves shared arithmetic | No target token to copy | Echo and SUB | Strong ADD survives low accuracy, SUB Exit passes only 2/7 nominally | FALSE_BEDROCK_SUSPECT |
| Every active state is exactly an additive surface mixture | Joint one-hot projection | B Exit versus H Exit | Increment from adding sum groups .1533 versus .0032 | FALSE_BEDROCK_SUSPECT for exact additivity |
| A single operator-independent point or a universal last-two-call rotation | Same k across operators and bare head rows | Remove offsets, compare PCA with unrotated directions | Weak centered transfer and model-specific alignment peaks | FALSE_BEDROCK_SUSPECT |
| Deletion removes the negative parallel component | Nonzero attention energy | Equal-length perpendicular control | Projection identity above, checked norms and orthogonality | CERTIFIED_BEDROCK for the specified edit |
| Opposition always sharpens, or never changes, active readout | All middle singles and both cumulative schedules | Orthogonal direction, ADD versus SUB | B/I declines, S ADD improvement, Q changes sign with window | FALSE_BEDROCK_SUSPECT for both universal claims |
| An abstract magnitude variable mediates successful answers, or training created one common algorithm | Only 2–9 observed for positive sums | Distinct answer boundaries, unbalanced realizations | Partial ranks leave interactions, no held-out causal mediation or training control | OPEN_BOUNDARY |

A next test could fit the additive operand model on training pairs, hold out both orders of each test pair and test transfer of a fixed sum decoder on residuals across operations. Matching both operand marginals across different sums is impossible because E[a]+E[b]=k within each group. To test causal mediation of a formatted answer, let the space token attend to the edited equals-sign states in later layers and intervene separately at that space token.


## Exact reproduction and evidence map

Run from `scratch/lpi206_ml_campaign` on this host with the pinned W8-A through W10-A probes, reference JSONs, snapshot links and local Hone release intact. The CPU forward uses FP32, including decoded Hone weights. Statistical reductions and geometry use FP64. Python 3.12.16, torch 2.15.0+cu132 (CPU tensors only), NumPy 2.5.5, SciPy 1.18.1, tokenizers 0.23.3 and safetensors 0.8.0. W10-A JSON SHA-256 `4465f2b59e2294da070b7247c10986962bed6385970a616ac115082e9c322a68`. The main probe verifies the old source and dependency chain, weight contents against the snapshot blob link or local digest, resolved cache identifier, config and tokenizer pins. All W10-A replay hashes match for states, raw, bare and Exit. The expanded decoder's independent passive h replay has maximum relative Frobenius discrepancy below 8×10⁻⁶. W10-A bare, framed lookup and framed middle pair scores agree within 10⁻¹⁰.

```bash
set -eo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
verify=$(mktemp -d "$PWD/.w11a-r4.XXXXXX")
for name in compositional_birth space_control; do
  script="scripts/probe_w11a_$name.py"
  result=w11a_results.json
  if [ "$name" = space_control ]; then result=w11a_space_control.json; fi
  sha256sum "$script"
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    time python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" $flags "$script"
    if [ "$flags" = "-I -B" ]; then cp "$result" "$verify/$result"; fi
    cmp "$verify/$result" "$result"
    sha256sum "$result"
  done
done
```

Both scripts reject any AST Assert node. The [receipt](RECEIPT_W11A.md) records the final runs. For a prompt index in `panels`, read `prompts`, `targets`, `models.M.tokens.ids` and the same row in `models.M.native` for full rank, full and conditional probability, log simplex and winning piece. Edits use the first 43 rows. For every call use `trajectory.yN`, `trajectory.hN`, `lens` and `gain`. The cross-family grid and middle tests are in `cross.PAIR`, with shared draws in `permutations`. Body tables round stored scores. The validation pass independently recomputed hit counts, simplex sums, true-digit means and intervention KLs from saved rows.

