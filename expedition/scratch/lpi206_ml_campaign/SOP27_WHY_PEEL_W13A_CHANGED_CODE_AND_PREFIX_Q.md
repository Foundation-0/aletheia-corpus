# W13-A · LPI-210 · Peel 6 · What survives a change from “5” to “ five”?

[Probe](scripts/probe_w13a_changed_code_and_prefix_q.py) · [Results](w13a_results.json) · [Receipt](RECEIPT_W13A.md) · [Peel 5](SOP27_WHY_PEEL_W12A_NONLINEAR_SUM_AND_MEDIATION.md)

**At h23, an addition contrast learned from digits can change the answer to a subtraction written in words while preserving English output.** The requested word wins 30/150 times in B and 48/150 in I. The requested digit wins zero times. The reverse intervention changes 111/150 and 104/150 answers to the requested digit. At h25 that reverse effect reaches 150/150 in both models. At h23 the explicit “five” to “seven” word swap fails in both, while “five” to “two” succeeds on 6−1.

The same six-dimensional span matters during ordinary prediction. Removing it at h23 drops digit ADD from 34 to 6 and 35 to 9 correct. An ADD centroid keyed to the true answer restores 7/7 and 5/5 newly lost disjoint subtractions. The dependence extends across output formats, with much smaller losses on subtraction than addition.

**The strongest layer-band effect on ADD comes before h23.** Deleting negative opposition at all positions in layers 9–18 leaves 19/36 and 23/36 correct. The h23 increase in unique sum variance shrinks by about 40% in both. Restricting that edit to the two operands leaves most of the increase intact. The data support a contribution from the prefix and a separate sensitivity to a wider middle-layer intervention. They leave the exact path between the two unresolved.

Unless marked otherwise, paired values follow B then I. The [certificate ledger](#t4--certificate-ledger) distinguishes finite effects from proposed explanations. The [reproduction section](#reproduction-and-audit) records verification status and hashes. All layers are zero-based.

## T1 · Scope, identities and native readout

The unit of observation is one distinct ordered prompt. All outcomes use the native next-token argmax over the full vocabulary, with no chat template, special tokens, answer restriction or sampling. B (Qwen2.5-1.5B) and I (Qwen2.5-1.5B-Instruct) have 28 layers and width 1536. Q (Qwen2.5-0.5B) has 24 layers and width 896. S (SmolLM2-360M) and H (Hone-0-v2-600Cell-Muon-125M) serve only in the answer-code audit. The live digit boundary is the last space of `a + b = ` or `c - d = `. Each digit is one token. The word boundary ends immediately after `equals` or `=`. The continuation includes its leading space. We check each candidate continuation from one through nine by tokenizing the complete string.

For c from 3 through 9 there are 2 + 3 + … + 8 = 35 positive differences. Removing 4−2, 6−3 and 8−4 leaves 32 rows. The disjoint counts by k from one through eight are 7, 6, 5, 4, 4, 3, 2 and 1. Excluding k = 1 first leaves 28 full and 25 disjoint. The literal ranges give 35 and 32 instead of the proposed 28 and 24. Restricting k to 2–8 gives 28 and 25. No other row has a subtrahend equal to the answer. For ADD use all positive ordered pairs with sum ≤9. Rows are sorted by sum then a for ADD, by c then d for SUB. The five saved panels overlap.

| JSON panel | Rows | Additive rank | Joint rank | Residual df after joint fit |
|---|---:|---:|---:|---:|
| ADD | 36 | 15 | 21 | 15 |
| SUB_ALL | 35 | 14 | 20 | 15 |
| SUB_DISJOINT_MULTI | 32 | 14 | 20 | 12 |
| SUB_MULTI | 28 | 13 | 18 | 10 |
| DISJOINT_2_8 | 25 | 13 | 18 | 7 |

### Template selection

The score sums native ADD and disjoint SUB correct counts across B and I. Ties would go to plain, then examples, then formatted. All audited strings and top IDs are in `prompts` and `audits`. The same prompts determine template choice and evaluation, so word accuracy is descriptive. “Any word” and “Any digit” count outputs in the corresponding ten-token lists over all 71 prompts. H has no single-token spaced zero and uses a sentinel outside the vocabulary. Its actual targets are one through nine.

- **plain** uses `two plus three equals` or `six minus one equals`.
- **examples** prepends `ten plus ten equals twenty\ntwenty minus ten equals ten\n` to plain.
- **formatted** uses `Write the answer as an English word.\n10 + 10 = twenty\n20 - 10 = ten\n2 + 3 =` and the analogous subtraction.

| Model | Template | Last ID | ADD | SUB all | Disjoint | Any word | Any digit |
|---|---|---|---|---|---|---|---|
| B | examples | 16819 | 36 | 35 | 32 | 71 | 0 |
| B | formatted | 284 | 36 | 31 | 28 | 67 | 0 |
| B | plain | 16819 | 17 | 4 | 4 | 24 | 0 |
| H | examples | 720 | 0 | 0 | 0 | 0 | 0 |
| H | formatted | 717 | 0 | 0 | 0 | 0 | 71 |
| H | plain | 720 | 0 | 0 | 0 | 0 | 0 |
| I | examples | 16819 | 36 | 35 | 32 | 71 | 0 |
| I | formatted | 284 | 35 | 32 | 29 | 67 | 0 |
| I | plain | 16819 | 7 | 2 | 2 | 10 | 0 |
| Q | examples | 16819 | 36 | 35 | 32 | 71 | 0 |
| Q | formatted | 284 | 27 | 34 | 31 | 61 | 0 |
| Q | plain | 16819 | 1 | 1 | 1 | 4 | 0 |
| S | examples | 16473 | 36 | 35 | 32 | 71 | 0 |
| S | formatted | 446 | 24 | 19 | 16 | 52 | 0 |
| S | plain | 16473 | 7 | 1 | 1 | 31 | 0 |

Token IDs in order from one to nine. Spaces separate numbers in the list. A plus sign joins pieces of a single split form. Only the leading-space word form is used for scoring.

| Model | Digit | Bare word | Spaced word |
|---|---|---|---|
| B | 16 17 18 19 20 21 22 23 24 | 603 19789 27856 34024 52670 50364 80185 67532 93223 | 825 1378 2326 3040 4236 4743 8094 8063 11627 |
| I | 16 17 18 19 20 21 22 23 24 | 603 19789 27856 34024 52670 50364 80185 67532 93223 | 825 1378 2326 3040 4236 4743 8094 8063 11627 |
| Q | 16 17 18 19 20 21 22 23 24 | 603 19789 27856 34024 52670 50364 80185 67532 93223 | 825 1378 2326 3040 4236 4743 8094 8063 11627 |
| S | 33 34 35 36 37 38 39 40 41 | 537 11355 16347 13996 14013 19619 27867 24258 31292 | 582 827 1296 1876 2531 2976 4962 4475 7462 |
| H | 286 340 559 681 699 837 910 983 994 | 547 85+6941 308+540 71+352 71+359 84+908 259+998 70+400 79+412 | 487 642 932 1184 1704 1810 3263 2709 4522 |

Native counts below follow the five-panel order above. The W12-A replay compares all 36 additions and the seven c−1 prompts. The suffix replay compares unchanged greedy outputs and 20 logits per prompt across both codes. Causal edits read the final position at the stated cut. Reusing earlier positions' unaltered keys and values is exact under the causal mask.

| Model | Digit | Word | W12 LP error | Suffix logit error |
|---|---|---|---|---|
| B | 34 · 35 · 32 · 28 · 25 | 36 · 35 · 32 · 28 · 25 | 9.3e-06 | 1.9e-05 |
| I | 35 · 35 · 32 · 28 · 25 | 36 · 35 · 32 · 28 · 25 | 4.9e-06 | 2.1e-05 |
| Q | 19 · 21 · 20 · 14 · 13 | 36 · 35 · 32 · 28 · 25 | 1.1e-05 | 2.1e-05 |

## T2 · E1 · Does a subtraction residual appear at the same MLP?

**Yes for B and I, across all four subtraction definitions.** The largest increase in unique difference variance on the 32 disjoint rows is the MLP step from y23 to h23. B rises from .05317 to .35649, I from .05642 to .38125. The corresponding ADD jumps are +.20107 and +.21156. The subtraction maxima occur later at h26. Q has a smaller maximum increase at h20 and loses unique variance across MLP 23, its last block.

At h23 both B and I decode 18/25 disjoint SUB answers from ADD and 18/28 ADD answers in reverse. Depth-adjusted tail counts are 1 and 2 out of 501 forward, 8 and 9 out of 501 in reverse. At y27 the counts become 23/25 and 22/25 forward, 28/28 in reverse for both. Q's smaller U still permits substantial decoding. The fraction of variance and the ability to rank seven prototypes measure different properties.

Let X be the final-position matrix, D the concatenated one-hot operand columns, C the answer indicators and P the orthogonal projector onto the indicated columns. D contains the intercept. We record U = ‖(P[D,C] − P[D])X‖²F / ‖X − mean(X)‖²F. Zero total variance gets U = 0. The statistic is a within-panel increase in explained variance. It is sensitive to the design and has no held-out interpretation. Each step compares with the immediately preceding cut in y0, h0, …, y(L−1), h(L−1), Exit order, starting at zero. Exit includes the final RMS normalization.

| Model | Panel | Largest step | Change | Peak | Peak U | y23 | h23 | Exit |
|---|---|---|---|---|---|---|---|---|
| B | ADD | h23 | 0.20107 | y27 | 0.35526 | 0.09371 | 0.29478 | 0.29967 |
| B | SUB_ALL | h23 | 0.33118 | h26 | 0.44694 | 0.06172 | 0.39290 | 0.37013 |
| B | SUB_DISJOINT_MULTI | h23 | 0.30332 | h26 | 0.41082 | 0.05317 | 0.35649 | 0.34587 |
| B | SUB_MULTI | h23 | 0.29951 | h26 | 0.40563 | 0.05255 | 0.35206 | 0.33669 |
| B | DISJOINT_2_8 | h23 | 0.27325 | h26 | 0.36865 | 0.04370 | 0.31695 | 0.31479 |
| I | ADD | h23 | 0.21156 | y27 | 0.36998 | 0.10122 | 0.31278 | 0.31767 |
| I | SUB_ALL | h23 | 0.35350 | h26 | 0.47572 | 0.06610 | 0.41960 | 0.40815 |
| I | SUB_DISJOINT_MULTI | h23 | 0.32483 | h26 | 0.43691 | 0.05642 | 0.38125 | 0.38005 |
| I | SUB_MULTI | h23 | 0.32051 | h26 | 0.43293 | 0.05660 | 0.37712 | 0.37874 |
| I | DISJOINT_2_8 | h23 | 0.29282 | h26 | 0.39260 | 0.04667 | 0.33949 | 0.35217 |
| Q | ADD | h20 | 0.04791 | y23 | 0.15734 | 0.15734 | 0.12541 | 0.11619 |
| Q | SUB_ALL | h20 | 0.03032 | y22 | 0.07329 | 0.07194 | 0.05915 | 0.05592 |
| Q | SUB_DISJOINT_MULTI | h20 | 0.02811 | y22 | 0.06831 | 0.06791 | 0.05637 | 0.05392 |
| Q | SUB_MULTI | h20 | 0.02661 | y23 | 0.06068 | 0.06068 | 0.04707 | 0.04580 |
| Q | DISJOINT_2_8 | h20 | 0.02484 | y23 | 0.05731 | 0.05731 | 0.04466 | 0.04334 |

### Transfer without fitted alignment

Residualize each panel separately with (I − P[D])X. This uses unlabeled recipient activations across the panel. The decoder is transductive. Only source centroids define the seven normalized directions. Test all shared answers 2–8 by maximum dot product after subtracting the source mean. AS trains on ADD, SA trains on SUB. For disjoint AS there are 25 test rows. SA has 28. The full and disjoint fits retain their nonshared rows when residualizing. The last two panels redo the fit on k ≥ 2. Best site gives the earliest tied maximum, including Exit.

Each cell gives correct count and, in parentheses, the numerator of a depth-adjusted permutation tail probability with denominator 501. The same 500 random permutations of seven answer identities apply across all cuts, keeping repeated realizations together. Each null contributes its maximum over depth within this direction and panel. Add one to the number of maxima at least as high as the observed count. Raw tails, null histograms, predictions and permutations are saved. No correction across models, panels or directions. Label exchangeability is a reference comparison, especially given uneven class counts.

| Model | Panel | Way | N | y23 | h23 | Last y | Exit | Best site | Best |
|---|---|---|---|---|---|---|---|---|---|
| B | SUB_DISJOINT_MULTI | AS | 25 | 4 (497) | 18 (1) | 23 (1) | 20 (1) | h26 | 23 (1) |
| B | SUB_DISJOINT_MULTI | SA | 28 | 6 (429) | 18 (8) | 28 (1) | 24 (2) | h26 | 28 (1) |
| B | SUB_ALL | AS | 28 | 5 (476) | 20 (1) | 26 (1) | 23 (1) | h26 | 26 (1) |
| B | SUB_ALL | SA | 28 | 6 (408) | 17 (14) | 28 (1) | 23 (2) | h26 | 28 (1) |
| B | SUB_MULTI | AS | 28 | 4 (475) | 21 (1) | 26 (1) | 24 (1) | h26 | 26 (1) |
| B | SUB_MULTI | SA | 28 | 9 (222) | 21 (1) | 27 (1) | 24 (1) | h26 | 27 (1) |
| B | DISJOINT_2_8 | AS | 25 | 5 (440) | 21 (1) | 22 (1) | 22 (1) | h25 | 22 (1) |
| B | DISJOINT_2_8 | SA | 28 | 11 (109) | 21 (1) | 27 (1) | 24 (1) | h26 | 27 (1) |
| I | SUB_DISJOINT_MULTI | AS | 25 | 4 (497) | 18 (2) | 22 (1) | 22 (1) | h25 | 22 (1) |
| I | SUB_DISJOINT_MULTI | SA | 28 | 6 (430) | 18 (9) | 28 (1) | 24 (2) | h26 | 28 (1) |
| I | SUB_ALL | AS | 28 | 5 (467) | 20 (2) | 26 (1) | 23 (1) | h26 | 26 (1) |
| I | SUB_ALL | SA | 28 | 7 (352) | 17 (14) | 28 (1) | 25 (1) | h26 | 28 (1) |
| I | SUB_MULTI | AS | 28 | 6 (404) | 22 (1) | 26 (1) | 23 (1) | h26 | 26 (1) |
| I | SUB_MULTI | SA | 28 | 9 (211) | 22 (1) | 27 (1) | 27 (1) | h25 | 27 (1) |
| I | DISJOINT_2_8 | AS | 25 | 5 (427) | 21 (1) | 22 (1) | 20 (1) | h25 | 23 (1) |
| I | DISJOINT_2_8 | SA | 28 | 11 (93) | 22 (1) | 27 (1) | 27 (1) | h25 | 27 (1) |
| Q | SUB_DISJOINT_MULTI | AS | 25 | 18 (2) | 16 (3) | 18 (2) | 17 (2) | h22 | 18 (2) |
| Q | SUB_DISJOINT_MULTI | SA | 28 | 18 (4) | 19 (3) | 18 (4) | 18 (4) | h23 | 19 (3) |
| Q | SUB_ALL | AS | 28 | 21 (2) | 18 (3) | 21 (2) | 19 (3) | h22 | 21 (2) |
| Q | SUB_ALL | SA | 28 | 18 (8) | 20 (3) | 18 (8) | 18 (8) | h23 | 20 (3) |
| Q | SUB_MULTI | AS | 28 | 23 (1) | 21 (1) | 23 (1) | 19 (1) | y22 | 24 (1) |
| Q | SUB_MULTI | SA | 28 | 23 (1) | 21 (1) | 23 (1) | 22 (1) | y23 | 23 (1) |
| Q | DISJOINT_2_8 | AS | 25 | 18 (1) | 17 (1) | 18 (1) | 17 (1) | h21 | 19 (1) |
| Q | DISJOINT_2_8 | SA | 28 | 23 (1) | 21 (1) | 23 (1) | 20 (1) | h20 | 23 (1) |

## T3 · E2 · Changing the answer code

**There is genuine cross-code steering at h23 and a strong directional asymmetry later.** The two-example template wins 136/136 on the selection score, ahead of formatted at 128 and plain at 30. It ends at token 16819 for B, I and Q. All three natively predict the correct spaced word on all 71 rows. For these tokenizers the native digit “5” has ID 20 and the spaced word “ five” has ID 4236.

- **Digit ADD into words.** At h23, WORD_SUB changes to the requested word 30 and 48 times out of 150, versus 0 and 0 for matched noise and 1 and 1 for the wrong donor. WORD_ADD gives 52 and 68 out of 168, versus 0 and 0, then 2 and 3. The disjoint SUB word margins rise +6.421 and +8.762 nats, and the digit margins rise +6.033 and +8.277. No digit in the audited list wins at any donor cut on a word prompt. One B h23 WORD_SUB output falls outside both lists.
- **A concrete success and failure.** On “six minus one equals” both models switch from “ five” to “ two” for the digit 5→2 contrast. For the specific 5→7 contrast every one of the four WORD_SUB and four WORD_ADD prompts for five still yields “ five” at h23 in both models. In the reverse direction, both do flip 6−1 from digit 5 to digit 7 there.
- **Word ADD into digits.** At h23, DIGIT_SUB changes to the requested digit in 111 and 104 cases, versus 0 and 0 for noise and 0 and 1 for the wrong donor. At h25 all 150 predictions change to the requested digit in each model, both controls zero. At y27 the counts are 146 and 147. In contrast, at y27 the forward WORD_SUB effect falls to 3 and 5 word flips with no digit hijack. Both margins still rise substantially. A large relative shift can leave a wide native lead intact.
- **What cosine can tell us.** At h23 mean digit-row cosine is .1681 and .1685, while spaced-word cosine is .1920 and .1917. There was no numerical threshold for “low” and both codes align. Word flips already occur at h22, yet there is no late switch into raw digits. This rules out the simple digit-hijack prediction on these trials. It permits a shared answer feature or a representation aligned with both output vocabularies. Q sharpens the asymmetry with zero h23 WORD_SUB flips and 76/78 reverse digit flips. It hits the requested digit on 140/150 attempts including initially wrong sources.

The h23 word effect depends on which answer is requested. On disjoint subtraction, targeting five succeeds on 13/21 and 16/21 trials. Targeting eight succeeds on 0/24 and 2/24. Targeting seven succeeds on 4/23 and 7/23 across all sources, despite failing in every case starting from five.

Use each ADD residual mean v(k) for k = 2,…,9. For every source realization with a shared answer, try all six other shared answers at unit gain. WORD_SUB and WORD_ADD receive digit ADD v(target) − v(source). DIGIT_SUB receives the corresponding word ADD contrast. The two subtraction sweeps each use 25 × 6 = 150 attempts, ADD uses 28 × 6 = 168. Matched noise has the same length and is orthogonal to the whole donor span. Wrong target cyclically advances the six available targets within each source and scores against the original requested target. It reuses the corresponding live forward. This preserves the multiset of donor lengths across the six trials.

The table reports **word flips (word margin) · digit flips (digit margin)**. Flips require a natively correct source. Eligible is that denominator. Margins average over all attempts and equal the change in log P(target) − log P(source) within each code in nats. The common log normalizer cancels exactly. A digit-margin change can occur while the winning output remains a word. Eligible-only margins, all top IDs, raw hits and per-attempt margins are in `E2`. The JSON field `target_shift` is an unnormalized target logit shift. Counts are paired interventions on reused prompts.

| Model | Recipient | Site | Eligible | Donor | Orthogonal | Wrong |
|---|---|---|---|---|---|---|
| B | WORD_ADD | h10 | 168 | 0 (+0.009) · 0 (+0.004) | 0 (-0.001) · 0 (+0.001) | 0 (+0.021) · 0 (+0.023) |
| B | WORD_ADD | h15 | 168 | 0 (+0.025) · 0 (-0.004) | 0 (+0.026) · 0 (+0.025) | 0 (-0.000) · 0 (+0.005) |
| B | WORD_ADD | h19 | 168 | 0 (+0.070) · 0 (+0.031) | 0 (+0.016) · 0 (+0.004) | 0 (+0.028) · 0 (+0.033) |
| B | WORD_ADD | h20 | 168 | 0 (+0.193) · 0 (+0.142) | 0 (+0.037) · 0 (+0.044) | 0 (+0.107) · 0 (+0.148) |
| B | WORD_ADD | h21 | 168 | 0 (+0.226) · 0 (+0.166) | 0 (+0.074) · 0 (+0.059) | 0 (+0.105) · 0 (+0.132) |
| B | WORD_ADD | h22 | 168 | 9 (+3.301) · 0 (+3.163) | 0 (+0.038) · 0 (+0.035) | 0 (+1.658) · 0 (+1.714) |
| B | WORD_ADD | y23 | 168 | 4 (+3.130) · 0 (+2.982) | 0 (+0.047) · 0 (+0.023) | 0 (+1.543) · 0 (+1.587) |
| B | WORD_ADD | h23 | 168 | 52 (+6.929) · 0 (+6.708) | 0 (+0.104) · 0 (+0.106) | 2 (+2.984) · 0 (+3.052) |
| B | WORD_ADD | h24 | 168 | 27 (+5.401) · 0 (+5.310) | 0 (+0.007) · 0 (-0.005) | 0 (+1.979) · 0 (+2.113) |
| B | WORD_ADD | h25 | 168 | 20 (+5.294) · 0 (+5.421) | 0 (+0.014) · 0 (+0.046) | 0 (+2.350) · 0 (+2.560) |
| B | WORD_ADD | h26 | 168 | 1 (+5.159) · 0 (+5.323) | 0 (-0.034) · 0 (-0.020) | 0 (+1.259) · 0 (+1.468) |
| B | WORD_ADD | y27 | 168 | 2 (+5.249) · 0 (+5.399) | 0 (+0.019) · 0 (+0.013) | 0 (+1.260) · 0 (+1.445) |
| B | WORD_ADD | h27 | 168 | 0 (+4.636) · 0 (+4.719) | 0 (+0.230) · 0 (+0.209) | 0 (+2.210) · 0 (+2.302) |
| B | WORD_SUB | h10 | 150 | 0 (+0.000) · 0 (-0.006) | 0 (+0.001) · 0 (+0.002) | 0 (+0.006) · 0 (+0.009) |
| B | WORD_SUB | h15 | 150 | 0 (+0.063) · 0 (+0.022) | 0 (+0.041) · 0 (+0.041) | 0 (+0.041) · 0 (+0.025) |
| B | WORD_SUB | h19 | 150 | 0 (+0.064) · 0 (+0.022) | 0 (+0.033) · 0 (+0.034) | 0 (+0.022) · 0 (+0.024) |
| B | WORD_SUB | h20 | 150 | 0 (+0.159) · 0 (+0.123) | 0 (+0.073) · 0 (+0.065) | 0 (+0.052) · 0 (+0.096) |
| B | WORD_SUB | h21 | 150 | 0 (+0.117) · 0 (+0.108) | 0 (+0.039) · 0 (+0.023) | 0 (+0.031) · 0 (+0.092) |
| B | WORD_SUB | h22 | 150 | 8 (+3.348) · 0 (+3.250) | 0 (+0.076) · 0 (+0.042) | 5 (+1.919) · 0 (+1.958) |
| B | WORD_SUB | y23 | 150 | 8 (+3.097) · 0 (+2.991) | 0 (+0.082) · 0 (+0.045) | 4 (+1.734) · 0 (+1.764) |
| B | WORD_SUB | h23 | 150 | 30 (+6.421) · 0 (+6.033) | 0 (+0.078) · 0 (+0.055) | 1 (+2.740) · 0 (+2.618) |
| B | WORD_SUB | h24 | 150 | 5 (+4.927) · 0 (+4.808) | 0 (+0.076) · 0 (+0.045) | 0 (+1.730) · 0 (+1.805) |
| B | WORD_SUB | h25 | 150 | 6 (+5.205) · 0 (+5.128) | 0 (+0.102) · 0 (+0.090) | 0 (+2.255) · 0 (+2.252) |
| B | WORD_SUB | h26 | 150 | 3 (+5.033) · 0 (+5.209) | 0 (-0.039) · 0 (+0.006) | 0 (+1.110) · 0 (+1.367) |
| B | WORD_SUB | y27 | 150 | 3 (+5.119) · 0 (+5.291) | 0 (-0.103) · 0 (-0.083) | 0 (+1.116) · 0 (+1.365) |
| B | WORD_SUB | h27 | 150 | 0 (+4.905) · 0 (+4.983) | 0 (+0.212) · 0 (+0.124) | 0 (+2.262) · 0 (+2.359) |
| B | DIGIT_SUB | h10 | 150 | 0 (-0.015) · 0 (-0.002) | 0 (-0.004) · 0 (-0.001) | 0 (-0.013) · 0 (-0.002) |
| B | DIGIT_SUB | h15 | 150 | 0 (-0.015) · 0 (+0.001) | 0 (+0.027) · 0 (+0.026) | 0 (-0.010) · 0 (-0.000) |
| B | DIGIT_SUB | h19 | 150 | 0 (-0.010) · 0 (+0.009) | 0 (+0.023) · 0 (+0.027) | 0 (-0.016) · 0 (+0.011) |
| B | DIGIT_SUB | h20 | 150 | 0 (+0.179) · 1 (+0.203) | 0 (+0.083) · 0 (+0.070) | 0 (+0.133) · 0 (+0.166) |
| B | DIGIT_SUB | h21 | 150 | 0 (+0.365) · 1 (+0.347) | 0 (+0.125) · 0 (+0.086) | 0 (+0.250) · 0 (+0.277) |
| B | DIGIT_SUB | h22 | 150 | 0 (+1.395) · 14 (+1.384) | 0 (+0.053) · 0 (+0.060) | 0 (+0.904) · 6 (+0.919) |
| B | DIGIT_SUB | y23 | 150 | 0 (+1.448) · 15 (+1.418) | 0 (+0.074) · 0 (+0.087) | 0 (+0.935) · 6 (+0.940) |
| B | DIGIT_SUB | h23 | 150 | 0 (+3.861) · 111 (+3.963) | 0 (+0.100) · 0 (+0.092) | 0 (+2.236) · 0 (+2.292) |
| B | DIGIT_SUB | h24 | 150 | 0 (+4.792) · 137 (+4.845) | 0 (+0.020) · 0 (+0.089) | 0 (+2.561) · 0 (+2.629) |
| B | DIGIT_SUB | h25 | 150 | 0 (+5.513) · 150 (+5.463) | 0 (-0.013) · 0 (-0.001) | 0 (+2.874) · 0 (+2.859) |
| B | DIGIT_SUB | h26 | 150 | 0 (+7.180) · 146 (+6.709) | 0 (-0.292) · 0 (-0.274) | 0 (+4.515) · 0 (+4.226) |
| B | DIGIT_SUB | y27 | 150 | 0 (+7.188) · 146 (+6.685) | 0 (-0.213) · 0 (-0.239) | 0 (+4.484) · 0 (+4.184) |
| B | DIGIT_SUB | h27 | 150 | 0 (+11.053) · 144 (+10.713) | 0 (+0.139) · 0 (+0.130) | 0 (+5.810) · 0 (+5.675) |
| I | WORD_ADD | h10 | 168 | 0 (+0.004) · 0 (-0.003) | 0 (-0.005) · 0 (-0.006) | 0 (+0.019) · 0 (+0.024) |
| I | WORD_ADD | h15 | 168 | 0 (+0.095) · 0 (+0.048) | 0 (+0.002) · 0 (-0.004) | 0 (+0.065) · 0 (+0.067) |
| I | WORD_ADD | h19 | 168 | 0 (+0.130) · 0 (+0.074) | 0 (+0.030) · 0 (+0.039) | 0 (+0.087) · 0 (+0.093) |
| I | WORD_ADD | h20 | 168 | 0 (+0.231) · 0 (+0.152) | 0 (+0.086) · 0 (+0.076) | 0 (+0.150) · 0 (+0.202) |
| I | WORD_ADD | h21 | 168 | 0 (+0.322) · 0 (+0.213) | 0 (+0.046) · 0 (+0.050) | 0 (+0.187) · 0 (+0.210) |
| I | WORD_ADD | h22 | 168 | 13 (+4.303) · 0 (+4.122) | 0 (+0.059) · 0 (+0.050) | 3 (+2.427) · 0 (+2.520) |
| I | WORD_ADD | y23 | 168 | 12 (+4.069) · 0 (+3.875) | 0 (+0.051) · 0 (+0.036) | 2 (+2.263) · 0 (+2.342) |
| I | WORD_ADD | h23 | 168 | 68 (+9.646) · 0 (+9.354) | 0 (+0.163) · 0 (+0.114) | 3 (+4.618) · 0 (+4.715) |
| I | WORD_ADD | h24 | 168 | 45 (+7.596) · 0 (+7.495) | 0 (+0.109) · 0 (+0.116) | 0 (+3.173) · 0 (+3.369) |
| I | WORD_ADD | h25 | 168 | 33 (+7.389) · 0 (+7.617) | 0 (+0.193) · 0 (+0.167) | 0 (+3.657) · 0 (+3.953) |
| I | WORD_ADD | h26 | 168 | 19 (+7.363) · 0 (+7.673) | 0 (+0.122) · 0 (+0.136) | 0 (+2.388) · 0 (+2.702) |
| I | WORD_ADD | y27 | 168 | 20 (+7.496) · 0 (+7.782) | 0 (+0.198) · 0 (+0.194) | 0 (+2.406) · 0 (+2.688) |
| I | WORD_ADD | h27 | 168 | 0 (+6.020) · 0 (+6.196) | 0 (+0.344) · 0 (+0.307) | 0 (+2.891) · 0 (+3.051) |
| I | WORD_SUB | h10 | 150 | 0 (-0.011) · 0 (-0.013) | 0 (+0.007) · 0 (+0.009) | 0 (-0.009) · 0 (+0.002) |
| I | WORD_SUB | h15 | 150 | 0 (+0.023) · 0 (-0.027) | 0 (+0.032) · 0 (+0.028) | 0 (+0.006) · 0 (-0.012) |
| I | WORD_SUB | h19 | 150 | 0 (+0.098) · 0 (+0.038) | 0 (+0.023) · 0 (+0.023) | 0 (+0.042) · 0 (+0.045) |
| I | WORD_SUB | h20 | 150 | 0 (+0.232) · 0 (+0.145) | 0 (+0.033) · 0 (+0.037) | 0 (+0.104) · 0 (+0.131) |
| I | WORD_SUB | h21 | 150 | 0 (+0.203) · 0 (+0.110) | 0 (+0.036) · 0 (+0.023) | 0 (+0.082) · 0 (+0.094) |
| I | WORD_SUB | h22 | 150 | 13 (+4.505) · 0 (+4.293) | 0 (+0.127) · 0 (+0.062) | 4 (+2.647) · 0 (+2.610) |
| I | WORD_SUB | y23 | 150 | 12 (+4.190) · 0 (+3.970) | 0 (+0.112) · 0 (+0.066) | 4 (+2.412) · 0 (+2.370) |
| I | WORD_SUB | h23 | 150 | 48 (+8.762) · 0 (+8.277) | 0 (+0.190) · 0 (+0.167) | 1 (+4.126) · 0 (+3.957) |
| I | WORD_SUB | h24 | 150 | 18 (+6.648) · 0 (+6.534) | 0 (+0.056) · 0 (+0.028) | 0 (+2.589) · 0 (+2.687) |
| I | WORD_SUB | h25 | 150 | 17 (+6.995) · 0 (+6.987) | 0 (+0.120) · 0 (+0.100) | 0 (+3.295) · 0 (+3.341) |
| I | WORD_SUB | h26 | 150 | 4 (+6.776) · 0 (+7.083) | 0 (+0.159) · 0 (+0.153) | 0 (+1.945) · 0 (+2.310) |
| I | WORD_SUB | y27 | 150 | 5 (+6.898) · 0 (+7.188) | 0 (+0.019) · 0 (+0.049) | 0 (+1.965) · 0 (+2.316) |
| I | WORD_SUB | h27 | 150 | 0 (+6.211) · 0 (+6.404) | 0 (+0.237) · 0 (+0.204) | 0 (+2.868) · 0 (+3.055) |
| I | DIGIT_SUB | h10 | 150 | 0 (-0.006) · 0 (+0.007) | 0 (+0.001) · 0 (-0.003) | 0 (+0.001) · 0 (+0.008) |
| I | DIGIT_SUB | h15 | 150 | 0 (+0.022) · 0 (+0.032) | 0 (+0.031) · 0 (+0.037) | 0 (+0.028) · 0 (+0.030) |
| I | DIGIT_SUB | h19 | 150 | 0 (-0.007) · 0 (+0.010) | 0 (+0.008) · 0 (+0.015) | 0 (-0.004) · 0 (+0.017) |
| I | DIGIT_SUB | h20 | 150 | 0 (+0.181) · 0 (+0.174) | 0 (+0.078) · 0 (+0.052) | 0 (+0.136) · 0 (+0.144) |
| I | DIGIT_SUB | h21 | 150 | 0 (+0.352) · 0 (+0.305) | 0 (+0.092) · 0 (+0.080) | 0 (+0.235) · 0 (+0.229) |
| I | DIGIT_SUB | h22 | 150 | 0 (+1.589) · 14 (+1.536) | 0 (+0.083) · 0 (+0.091) | 0 (+1.040) · 5 (+1.021) |
| I | DIGIT_SUB | y23 | 150 | 0 (+1.662) · 15 (+1.577) | 0 (+0.086) · 0 (+0.071) | 0 (+1.088) · 6 (+1.050) |
| I | DIGIT_SUB | h23 | 150 | 0 (+4.250) · 104 (+4.305) | 0 (+0.122) · 0 (+0.056) | 0 (+2.469) · 1 (+2.492) |
| I | DIGIT_SUB | h24 | 150 | 0 (+5.276) · 133 (+5.367) | 0 (+0.030) · 0 (+0.107) | 0 (+2.808) · 0 (+2.889) |
| I | DIGIT_SUB | h25 | 150 | 0 (+6.087) · 150 (+6.090) | 0 (-0.048) · 0 (-0.067) | 0 (+3.120) · 0 (+3.115) |
| I | DIGIT_SUB | h26 | 150 | 0 (+7.624) · 147 (+7.201) | 0 (-0.244) · 0 (-0.263) | 0 (+4.405) · 0 (+4.148) |
| I | DIGIT_SUB | y27 | 150 | 0 (+7.586) · 147 (+7.158) | 0 (-0.365) · 0 (-0.363) | 0 (+4.362) · 0 (+4.107) |
| I | DIGIT_SUB | h27 | 150 | 0 (+11.390) · 146 (+11.023) | 0 (+0.198) · 0 (+0.202) | 0 (+5.893) · 0 (+5.716) |
| Q | WORD_ADD | h10 | 168 | 0 (-0.009) · 0 (-0.023) | 0 (+0.009) · 0 (+0.011) | 0 (-0.033) · 0 (-0.039) |
| Q | WORD_ADD | h15 | 168 | 0 (+0.153) · 0 (+0.118) | 0 (+0.054) · 0 (+0.062) | 0 (+0.057) · 0 (+0.065) |
| Q | WORD_ADD | h19 | 168 | 12 (+1.807) · 0 (+1.985) | 0 (+0.005) · 0 (+0.024) | 0 (+0.689) · 0 (+0.811) |
| Q | WORD_ADD | h20 | 168 | 24 (+3.007) · 0 (+3.395) | 0 (+0.050) · 0 (+0.054) | 2 (+1.207) · 0 (+1.431) |
| Q | WORD_ADD | h21 | 168 | 13 (+2.670) · 0 (+3.034) | 0 (+0.000) · 0 (+0.006) | 0 (+0.917) · 0 (+1.121) |
| Q | WORD_ADD | h22 | 168 | 8 (+2.644) · 0 (+3.039) | 0 (-0.006) · 0 (-0.001) | 0 (+0.754) · 0 (+0.894) |
| Q | WORD_ADD | y23 | 168 | 8 (+2.661) · 0 (+3.050) | 0 (-0.037) · 0 (-0.018) | 0 (+0.771) · 0 (+0.906) |
| Q | WORD_ADD | h23 | 168 | 7 (+2.383) · 0 (+2.692) | 0 (+0.031) · 0 (+0.042) | 0 (+1.091) · 0 (+1.242) |
| Q | WORD_SUB | h10 | 150 | 0 (+0.061) · 0 (+0.058) | 0 (+0.005) · 0 (+0.006) | 0 (+0.041) · 0 (+0.040) |
| Q | WORD_SUB | h15 | 150 | 0 (+0.189) · 0 (+0.121) | 0 (+0.036) · 0 (+0.031) | 0 (+0.127) · 0 (+0.095) |
| Q | WORD_SUB | h19 | 150 | 0 (+1.418) · 0 (+1.480) | 0 (+0.118) · 0 (+0.120) | 0 (+0.693) · 0 (+0.715) |
| Q | WORD_SUB | h20 | 150 | 3 (+2.643) · 0 (+2.897) | 0 (+0.026) · 0 (+0.035) | 0 (+1.163) · 0 (+1.308) |
| Q | WORD_SUB | h21 | 150 | 1 (+2.635) · 0 (+2.973) | 0 (-0.012) · 0 (-0.024) | 0 (+1.117) · 0 (+1.310) |
| Q | WORD_SUB | h22 | 150 | 0 (+2.708) · 0 (+3.062) | 0 (+0.034) · 0 (+0.018) | 0 (+0.802) · 0 (+0.912) |
| Q | WORD_SUB | y23 | 150 | 0 (+2.716) · 0 (+3.067) | 0 (-0.044) · 0 (-0.070) | 0 (+0.809) · 0 (+0.917) |
| Q | WORD_SUB | h23 | 150 | 0 (+2.410) · 0 (+2.684) | 0 (+0.048) · 0 (+0.051) | 0 (+1.140) · 0 (+1.268) |
| Q | DIGIT_SUB | h10 | 78 | 0 (+0.010) · 0 (-0.000) | 0 (+0.009) · 0 (+0.010) | 0 (+0.003) · 0 (-0.002) |
| Q | DIGIT_SUB | h15 | 78 | 0 (+0.216) · 1 (+0.149) | 0 (+0.028) · 0 (+0.022) | 0 (+0.168) · 2 (+0.116) |
| Q | DIGIT_SUB | h19 | 78 | 0 (+1.667) · 43 (+1.802) | 0 (+0.048) · 1 (+0.064) | 0 (+0.822) · 0 (+0.906) |
| Q | DIGIT_SUB | h20 | 78 | 0 (+2.819) · 64 (+3.165) | 0 (+0.051) · 0 (+0.021) | 0 (+1.354) · 0 (+1.511) |
| Q | DIGIT_SUB | h21 | 78 | 0 (+3.531) · 71 (+3.895) | 0 (+0.062) · 1 (+0.061) | 0 (+1.572) · 0 (+1.708) |
| Q | DIGIT_SUB | h22 | 78 | 0 (+6.529) · 69 (+7.345) | 0 (-0.023) · 1 (-0.037) | 0 (+4.317) · 0 (+4.811) |
| Q | DIGIT_SUB | y23 | 78 | 0 (+6.514) · 69 (+7.383) | 0 (-0.032) · 0 (-0.056) | 0 (+4.313) · 0 (+4.843) |
| Q | DIGIT_SUB | h23 | 78 | 0 (+6.991) · 76 (+8.034) | 0 (+0.012) · 2 (+0.039) | 0 (+3.476) · 0 (+4.037) |

### Raw targets and output format

Each entry gives requested target hits · any token in that code, across all attempts. This also counts native errors, which matter for Q. A different word or an unrelated token can win even when the requested target margin rises.

| Model | Recipient | Cut | Trials | Word | Digit |
|---|---|---|---|---|---|
| B | WORD_ADD | h21 | 168 | 0 · 168 | 0 · 0 |
| B | WORD_SUB | h21 | 150 | 0 · 150 | 0 · 0 |
| B | WORD_ADD | y23 | 168 | 4 · 168 | 0 · 0 |
| B | WORD_SUB | y23 | 150 | 8 · 150 | 0 · 0 |
| B | WORD_ADD | h23 | 168 | 52 · 168 | 0 · 0 |
| B | WORD_SUB | h23 | 150 | 30 · 149 | 0 · 0 |
| B | WORD_ADD | y27 | 168 | 2 · 168 | 0 · 0 |
| B | WORD_SUB | y27 | 150 | 3 · 150 | 0 · 0 |
| B | DIGIT_SUB | h21 | 150 | 0 · 0 | 1 · 150 |
| B | DIGIT_SUB | y23 | 150 | 0 · 0 | 15 · 150 |
| B | DIGIT_SUB | h23 | 150 | 0 · 0 | 111 · 150 |
| B | DIGIT_SUB | y27 | 150 | 0 · 0 | 146 · 150 |
| I | WORD_ADD | h21 | 168 | 0 · 168 | 0 · 0 |
| I | WORD_SUB | h21 | 150 | 0 · 150 | 0 · 0 |
| I | WORD_ADD | y23 | 168 | 12 · 168 | 0 · 0 |
| I | WORD_SUB | y23 | 150 | 12 · 150 | 0 · 0 |
| I | WORD_ADD | h23 | 168 | 68 · 168 | 0 · 0 |
| I | WORD_SUB | h23 | 150 | 48 · 150 | 0 · 0 |
| I | WORD_ADD | y27 | 168 | 20 · 168 | 0 · 0 |
| I | WORD_SUB | y27 | 150 | 5 · 150 | 0 · 0 |
| I | DIGIT_SUB | h21 | 150 | 0 · 0 | 0 · 150 |
| I | DIGIT_SUB | y23 | 150 | 0 · 0 | 15 · 150 |
| I | DIGIT_SUB | h23 | 150 | 0 · 0 | 104 · 150 |
| I | DIGIT_SUB | y27 | 150 | 0 · 0 | 147 · 150 |
| Q | WORD_ADD | h21 | 168 | 13 · 168 | 0 · 0 |
| Q | WORD_SUB | h21 | 150 | 1 · 150 | 0 · 0 |
| Q | WORD_ADD | y23 | 168 | 8 · 168 | 0 · 0 |
| Q | WORD_SUB | y23 | 150 | 0 · 150 | 0 · 0 |
| Q | WORD_ADD | h23 | 168 | 7 · 168 | 0 · 0 |
| Q | WORD_SUB | h23 | 150 | 0 · 150 | 0 · 0 |
| Q | DIGIT_SUB | h21 | 150 | 0 · 0 | 135 · 150 |
| Q | DIGIT_SUB | y23 | 150 | 0 · 0 | 139 · 150 |
| Q | DIGIT_SUB | h23 | 150 | 0 · 0 | 140 · 150 |

### Alignment with tied output rows

These are mean direct cosines between v_digit(k) and the corresponding unembedding row, equally weighting 2–9. No centering of output rows or fitted rotation. The JSON includes all individual values at both cuts from layer 15 through Exit under `cosines`, with `answer` denoting the digit. Direct cosine alone cannot identify the downstream effect of RMS normalization and later blocks.

| Model | Site | Digit | Word |
|---|---|---|---|
| B | y15 | +0.0045 | +0.0025 |
| B | h15 | +0.0052 | +0.0005 |
| B | y16 | +0.0064 | +0.0078 |
| B | h16 | +0.0020 | +0.0004 |
| B | y17 | +0.0020 | -0.0002 |
| B | h17 | +0.0029 | +0.0029 |
| B | y18 | +0.0031 | +0.0030 |
| B | h18 | +0.0087 | +0.0064 |
| B | y19 | +0.0103 | +0.0102 |
| B | h19 | +0.0107 | +0.0160 |
| B | y20 | +0.0076 | +0.0138 |
| B | h20 | +0.0185 | +0.0208 |
| B | y21 | +0.0181 | +0.0214 |
| B | h21 | +0.0170 | +0.0231 |
| B | y22 | +0.0461 | +0.0572 |
| B | h22 | +0.0940 | +0.1122 |
| B | y23 | +0.0932 | +0.1108 |
| B | h23 | +0.1681 | +0.1920 |
| B | y24 | +0.1678 | +0.1916 |
| B | h24 | +0.1554 | +0.1779 |
| B | y25 | +0.1561 | +0.1800 |
| B | h25 | +0.1563 | +0.1796 |
| B | y26 | +0.1566 | +0.1797 |
| B | h26 | +0.1923 | +0.2219 |
| B | y27 | +0.1914 | +0.2213 |
| B | h27 | +0.1246 | +0.1435 |
| B | Exit | +0.1162 | +0.1334 |
| I | y15 | +0.0020 | +0.0006 |
| I | h15 | +0.0030 | -0.0009 |
| I | y16 | +0.0045 | +0.0056 |
| I | h16 | +0.0003 | -0.0004 |
| I | y17 | +0.0000 | -0.0008 |
| I | h17 | +0.0042 | +0.0053 |
| I | y18 | +0.0042 | +0.0051 |
| I | h18 | +0.0110 | +0.0077 |
| I | y19 | +0.0127 | +0.0121 |
| I | h19 | +0.0120 | +0.0193 |
| I | y20 | +0.0087 | +0.0161 |
| I | h20 | +0.0196 | +0.0228 |
| I | y21 | +0.0192 | +0.0235 |
| I | h21 | +0.0181 | +0.0256 |
| I | y22 | +0.0455 | +0.0582 |
| I | h22 | +0.0949 | +0.1130 |
| I | y23 | +0.0941 | +0.1115 |
| I | h23 | +0.1685 | +0.1917 |
| I | y24 | +0.1681 | +0.1912 |
| I | h24 | +0.1524 | +0.1732 |
| I | y25 | +0.1532 | +0.1755 |
| I | h25 | +0.1505 | +0.1714 |
| I | y26 | +0.1509 | +0.1716 |
| I | h26 | +0.1857 | +0.2139 |
| I | y27 | +0.1849 | +0.2133 |
| I | h27 | +0.1224 | +0.1404 |
| I | Exit | +0.1170 | +0.1323 |
| Q | y15 | +0.0133 | +0.0157 |
| Q | h15 | +0.0073 | +0.0072 |
| Q | y16 | +0.0014 | +0.0021 |
| Q | h16 | +0.0040 | +0.0037 |
| Q | y17 | +0.0055 | +0.0055 |
| Q | h17 | +0.0361 | +0.0415 |
| Q | y18 | +0.0334 | +0.0392 |
| Q | h18 | +0.0548 | +0.0660 |
| Q | y19 | +0.0552 | +0.0673 |
| Q | h19 | +0.0984 | +0.1067 |
| Q | y20 | +0.0989 | +0.1070 |
| Q | h20 | +0.1638 | +0.1806 |
| Q | y21 | +0.1642 | +0.1840 |
| Q | h21 | +0.1813 | +0.1958 |
| Q | y22 | +0.1820 | +0.1969 |
| Q | h22 | +0.2032 | +0.2165 |
| Q | y23 | +0.2044 | +0.2180 |
| Q | h23 | +0.1409 | +0.1474 |
| Q | Exit | +0.1319 | +0.1393 |

## T3 · E3 · Removing and restoring the ADD span

**A six-dimensional digit ADD span has a selective causal effect.** At h23 the eight random projections leave the four B/I panel baselines intact on every draw. Removing the estimated span costs 28 and 26 correct digit additions, 7 and 5 disjoint digit subtractions, 16 and 15 word additions, and 5 word subtractions each. For the 25 disjoint rows with an ADD donor, all 7 and 5 lost answers return (100% each). No new errors appear in that subset. These losses measure dependence of particular greedy predictions on the removed projection.

The sixth and seventh h23 singular values are 14.65961 and 3.03×10⁻¹⁴ in B, 15.91430 and 3.41×10⁻¹⁴ in I. The rank-six split is numerically well separated.

The neighbors matter. Removing the separately estimated y23 span already harms digit ADD, leaving 18 and 21 correct. Removing the y27 span leaves only 3 and 6. At y27 rescue recovers 8/15 (53.33%) and 7/14 (50%) disjoint losses. A stronger effect of removal can coexist with weaker replacement by a centroid. Q recovers 0/12 at h23, despite a substantial ablation effect. Those 12 are lost initially correct answers, even though the net decrease is only 10 because two other rows improve. After rescue Q predicts 6 for all 25 rows.

Take the right singular vectors of the eight raw digit ADD residual centroids with singular values above 10⁻⁹ of the largest. The expected maximum rank is **six**. The count-weighted sum and the count-weighted k sum both vanish because the constant and k = a + b are in the operand design. Six directions occupy 0.391% of B/I width. Project out the uncentered state component in that span at just the final position. Use eight seeded equal-rank Gaussian QR bases in its orthogonal complement, shared between codes. Random projections match dimension, with no guarantee of equal removed energy. The span is estimated in sample for ADD.

Each cell shows ablated correct · random mean [range]. Recovery gives recovered / originally correct answers lost, then native → ablated → restored on the **25** eligible disjoint rows. A 0/0 has undefined recovery. The donor is the single ADD centroid for the known correct answer. There is no fitted SUB direction. This uses the true label, so rescue tests conditional sufficiency. No donor exists for one. The JSON includes the 28-row comparison, gains, new losses and top IDs.

| Model | Code | Site | Rank | ADD 36 | Disjoint 32 | SUB_MULTI 28 | Recovery and counts |
|---|---|---|---|---|---|---|---|
| B | digit | h23 | 6 | 6 · 34.000 [34,34] | 25 · 32.000 [32,32] | 20 · 28.000 [28,28] | 7/7 · 25→18→25 |
| B | digit | y23 | 6 | 18 · 34.000 [34,34] | 32 · 32.000 [32,32] | 26 · 28.000 [28,28] | 0/0 · 25→25→25 |
| B | digit | y27 | 6 | 3 · 34.000 [34,34] | 17 · 32.000 [32,32] | 12 · 28.000 [28,28] | 8/15 · 25→10→18 |
| B | word | h23 | 6 | 20 · 36.000 [36,36] | 27 · 32.000 [32,32] | 22 · 28.000 [28,28] | — |
| B | word | y23 | 6 | 34 · 36.000 [36,36] | 30 · 32.000 [32,32] | 25 · 28.000 [28,28] | — |
| B | word | y27 | 6 | 29 · 36.000 [36,36] | 28 · 32.000 [32,32] | 23 · 28.000 [28,28] | — |
| I | digit | h23 | 6 | 9 · 35.000 [35,35] | 27 · 32.000 [32,32] | 22 · 28.000 [28,28] | 5/5 · 25→20→25 |
| I | digit | y23 | 6 | 21 · 35.000 [35,35] | 30 · 32.000 [32,32] | 25 · 28.000 [28,28] | 2/2 · 25→23→25 |
| I | digit | y27 | 6 | 6 · 35.000 [35,35] | 18 · 32.000 [32,32] | 13 · 28.000 [28,28] | 7/14 · 25→11→18 |
| I | word | h23 | 6 | 21 · 36.000 [36,36] | 27 · 32.000 [32,32] | 23 · 28.000 [28,28] | — |
| I | word | y23 | 6 | 35 · 36.000 [36,36] | 30 · 32.000 [32,32] | 25 · 28.000 [28,28] | — |
| I | word | y27 | 6 | 28 · 36.000 [36,36] | 27 · 32.000 [32,32] | 22 · 28.000 [28,28] | — |
| Q | digit | h23 | 6 | 5 · 19.250 [15,22] | 3 · 19.750 [16,24] | 3 · 14.000 [9,19] | 0/12 · 13→3→3 |
| Q | digit | y23 | 6 | 4 · 19.125 [19,20] | 10 · 19.375 [18,20] | 3 · 13.375 [11,15] | 10/11 · 13→3→20 |
| Q | word | h23 | 6 | 28 · 36.000 [36,36] | 31 · 32.000 [32,32] | 27 · 28.000 [28,28] | — |
| Q | word | y23 | 6 | 32 · 36.000 [36,36] | 31 · 32.000 [32,32] | 27 · 28.000 [28,28] | — |

## T3 · E4 · Localizing negative opposition

**Both operands matter for ADD. The strongest band effect involves more than the operands.** Across all layers, deleting q only at the operator leaves 34 and 35 correct. Editing the first operand leaves 32 and 34, the second 31 and 32. Editing both leaves 21 and 29, against eight-control ranges of 31–33 and 32–35. Prefix-only leaves 21 and 26, all positions 19 and 17. In those three joint schedules, ADD count, mean true log probability change and h23 U each fall below every control in both models. Single-role losses cannot be added to explain a joint edit.

- **Before the MLP.** After the all-position middle edit, y23 ADD U is .08435 and .08683. It reaches .20484 and .21315 at h23, below every matched draw. The MLP increment falls from +.20107 and +.21156 to +.12049 and +.12632. These increments are also below the control ranges of .14225–.17292 and .13590–.16190. Appendix B distinguishes the incoming level from the step itself.
- **Operand hypothesis.** Early operand deletion gives steps of +.17396 and +.18596, below all controls. Middle operand deletion gives +.19317 and +.19933, inside both control ranges, while accuracy falls to 29 and 31. B's middle operand h23 U ranks sixth. The all-position middle result cannot be attributed solely to removing q on the two operands. Birth-band deletion leaves 35 correct in both models and improves the true log probability. Late deletion has no effect on the h23 state by causality.
- **Counterexamples.** Prefix-only deletion leaves disjoint SUB at 32/32 in both models although the mean true log probability falls by .1688 and .1433 nats. All-position deletion leaves 29 and 30, with B tied at the control minimum. Q improves from 20 to 27 disjoint answers under both prefix-only and all-position deletion. Its ADD score improves from 19 to 26 with operator-only deletion. These measurements exclude a uniform requirement for q across roles, tasks and checkpoints.

For incoming x and attention update a, set y = x + a, m = MLP(y), g = ⟨m − MLP(x),a⟩ / ‖a‖² and q = min(0,g)a. On the deletion branch subtract q from y + m before propagating to the next layer. This is a finite-difference projection of the block response. It does not isolate a single gate. At every edited trie node each control subtracts Gaussian noise projected off its **own** current attention update and normalized to the deletion branch's local ‖q‖. This pairs the budgets even when trajectories diverge. Eight independent seeded fields are reused across schedules within each model. Identical prefixes share a node and perturbation. Every changed descendant is recomputed, including later attention reads.

For B, I and Q the operator IDs are 488 for plus and 481 for minus, the equals ID is 284 and the standalone space ID is 220. The six roles are first operand, operator including its leading space, separate gap, second operand, equals including its leading space and final space. Prefix comprises roles 0–3. Early spans layers 0–8, middle 9–18, birth 19–24 and late 25–27. Q ends at 23 so its birth band ends there and it has no late band. The joint operand edits early and in the middle test the operand hypothesis directly. A late intervention cannot change an earlier state. To reduce runtime I retained the individual operand tests across all layers and tested the two operands jointly within early and middle bands. I omitted the prior draft’s four extra tests of a single operand within a single band. These results cannot separate a from b within either band. Small numerical discrepancies can arise from matrix batch shape.

Each entry gives deletion · control mean [min,max] followed by the ascending rank among nine including deletion, with the full tie interval. Rank 1 alone means below every control. The smallest possible one-sided reference tail is 1/9. Ranks use unrounded values. A displayed zero may be a rounded nonzero. These ranks describe eight draws across many dependent comparisons. Δ log P is the mean change in full-vocabulary true digit log probability in nats. Compare absolute h23 U with native U in E1. The JSON also stores y23, all seeds, per-row log probability changes, token IDs, edit checks and results on all five panels.

### ADD (36 prompts)

| Model | Scope | Correct | Δ log P | h23 U |
|---|---|---|---|---|
| B | a | 32 · 34.000 [34,34] 1 | -0.1660 · -0.0135 [-0.0333,-0.0008] 1 | 0.26375 · 0.29329 [0.28815,0.29864] 1 |
| B | operator | 34 · 34.000 [34,34] 1–9 | 0.0021 · -0.0011 [-0.0077,0.0104] 7 | 0.29393 · 0.29543 [0.29326,0.29896] 3 |
| B | gap | 34 · 33.750 [31,35] 3–7 | -0.0698 · -0.0264 [-0.1107,0.0475] 2 | 0.29414 · 0.29210 [0.28077,0.31004] 7 |
| B | b | 31 · 33.000 [32,34] 1 | -0.1607 · -0.0629 [-0.0937,-0.0335] 1 | 0.28675 · 0.28120 [0.27743,0.28675] 8 |
| B | equals | 32 · 33.375 [32,34] 1–3 | -0.0547 · -0.0660 [-0.1099,-0.0313] 7 | 0.29030 · 0.28602 [0.27824,0.29182] 8 |
| B | final | 33 · 32.250 [30,34] 4–7 | 0.0794 · -0.0548 [-0.1303,0.0118] 9 | 0.27161 · 0.27256 [0.26461,0.28630] 6 |
| B | operands_ab | 21 · 32.250 [31,33] 1 | -0.3529 · -0.0781 [-0.1292,-0.0454] 1 | 0.25436 · 0.27966 [0.27348,0.28739] 1 |
| B | prefix_only | 21 · 32.500 [30,35] 1 | -0.4464 · -0.1085 [-0.1901,0.0020] 1 | 0.25290 · 0.27720 [0.26585,0.29870] 1 |
| B | all_positions | 19 · 26.375 [23,33] 1 | -0.5303 · -0.2793 [-0.4148,-0.0612] 1 | 0.20851 · 0.24275 [0.21879,0.27028] 1 |
| B | early_all | 28 · 33.250 [31,35] 1 | -0.2043 · -0.0370 [-0.1282,0.0508] 1 | 0.26005 · 0.29184 [0.28089,0.31000] 1 |
| B | middle_all | 19 · 29.375 [26,33] 1 | -0.5613 · -0.1762 [-0.2836,-0.0553] 1 | 0.20484 · 0.25755 [0.24659,0.27910] 1 |
| B | birth_all | 35 · 34.125 [34,35] 8–9 | 0.1872 · -0.0365 [-0.0764,-0.0217] 9 | 0.30783 · 0.28303 [0.27193,0.29079] 9 |
| B | late_all | 34 · 34.000 [34,34] 1–9 | 0.0056 · 0.0003 [-0.0020,0.0026] 9 | 0.29478 · 0.29478 [0.29478,0.29478] 1–9 |
| B | early_ab | 31 · 34.000 [34,34] 1 | -0.1502 · -0.0113 [-0.0375,0.0191] 1 | 0.26744 · 0.29395 [0.28696,0.30270] 1 |
| B | middle_ab | 29 · 32.750 [32,34] 1 | -0.1829 · -0.0612 [-0.0892,-0.0394] 1 | 0.28137 · 0.28186 [0.27900,0.28693] 6 |
| I | a | 34 · 35.000 [35,35] 1 | -0.1378 · -0.0105 [-0.0203,0.0005] 1 | 0.28518 · 0.31141 [0.30551,0.31565] 1 |
| I | operator | 35 · 35.000 [35,35] 1–9 | 0.0006 · -0.0069 [-0.0185,0.0205] 7 | 0.31181 · 0.31333 [0.30952,0.31694] 3 |
| I | gap | 35 · 34.375 [34,35] 6–9 | -0.0566 · -0.0449 [-0.0865,-0.0093] 3 | 0.31094 · 0.30522 [0.29875,0.31259] 7 |
| I | b | 32 · 33.625 [32,35] 1–3 | -0.1801 · -0.0648 [-0.0821,-0.0521] 1 | 0.29829 · 0.30233 [0.29517,0.30778] 3 |
| I | equals | 33 · 34.375 [34,35] 1 | -0.0889 · -0.0587 [-0.0881,-0.0336] 1 | 0.30200 · 0.30160 [0.29663,0.30778] 5 |
| I | final | 35 · 32.750 [31,34] 9 | 0.0164 · -0.0978 [-0.1454,-0.0540] 9 | 0.29054 · 0.27478 [0.26562,0.28242] 9 |
| I | operands_ab | 29 · 33.625 [32,35] 1 | -0.3473 · -0.0767 [-0.1052,-0.0542] 1 | 0.26810 · 0.30063 [0.29156,0.31032] 1 |
| I | prefix_only | 26 · 32.750 [30,34] 1 | -0.4439 · -0.1374 [-0.2338,-0.0750] 1 | 0.26330 · 0.29206 [0.27775,0.30887] 1 |
| I | all_positions | 17 · 26.750 [23,31] 1 | -0.6448 · -0.3630 [-0.4508,-0.2913] 1 | 0.21270 · 0.24045 [0.22619,0.25230] 1 |
| I | early_all | 31 · 34.000 [33,35] 1 | -0.2281 · -0.0498 [-0.1051,0.0001] 1 | 0.26393 · 0.30352 [0.29369,0.31305] 1 |
| I | middle_all | 23 · 28.375 [25,31] 1 | -0.6022 · -0.2698 [-0.4093,-0.1315] 1 | 0.21315 · 0.26046 [0.24934,0.27399] 1 |
| I | birth_all | 35 · 34.750 [34,35] 3–9 | 0.1681 · -0.0253 [-0.0403,-0.0025] 9 | 0.32253 · 0.29990 [0.29148,0.30818] 9 |
| I | late_all | 35 · 35.000 [35,35] 1–9 | 0.0074 · 0.0005 [-0.0037,0.0041] 9 | 0.31278 · 0.31278 [0.31278,0.31278] 1–9 |
| I | early_ab | 34 · 34.875 [34,35] 1–2 | -0.1251 · -0.0141 [-0.0279,0.0071] 1 | 0.28455 · 0.31206 [0.30561,0.31882] 1 |
| I | middle_ab | 31 · 34.000 [32,35] 1 | -0.2144 · -0.0561 [-0.0727,-0.0347] 1 | 0.29396 · 0.30254 [0.29548,0.30907] 1 |
| Q | a | 16 · 17.375 [15,21] 2–4 | -0.1490 · -0.0791 [-0.1434,0.0071] 1 | 0.10960 · 0.11746 [0.11136,0.12615] 1 |
| Q | operator | 26 · 18.125 [16,21] 9 | 0.2705 · -0.0797 [-0.1273,-0.0099] 9 | 0.16868 · 0.11494 [0.10725,0.12916] 9 |
| Q | gap | 19 · 19.375 [19,21] 1–7 | -0.0195 · -0.0052 [-0.0585,0.0306] 4 | 0.12974 · 0.12417 [0.11825,0.12713] 9 |
| Q | b | 14 · 19.875 [19,21] 1 | -0.1720 · -0.0366 [-0.0717,0.0033] 1 | 0.11974 · 0.12441 [0.11647,0.12984] 2 |
| Q | equals | 19 · 19.125 [17,21] 4–5 | 0.0050 · -0.0210 [-0.0424,0.0226] 8 | 0.12381 · 0.12632 [0.11890,0.13040] 3 |
| Q | final | 20 · 17.250 [15,19] 9 | 0.1295 · -0.0565 [-0.1277,0.0089] 9 | 0.12684 · 0.12895 [0.11814,0.14953] 5 |
| Q | operands_ab | 11 · 17.750 [15,20] 1 | -0.3080 · -0.1144 [-0.2008,-0.0153] 1 | 0.10703 · 0.11688 [0.10406,0.12752] 2 |
| Q | prefix_only | 14 · 15.500 [12,21] 3–5 | -0.0980 · -0.1873 [-0.3166,0.0050] 8 | 0.12782 · 0.10746 [0.09505,0.13095] 8 |
| Q | all_positions | 18 · 13.500 [8,16] 9 | 0.0523 · -0.2594 [-0.3828,-0.0527] 9 | 0.12832 · 0.11649 [0.09905,0.16945] 8 |
| Q | early_all | 16 · 17.000 [14,23] 3–5 | -0.0555 · -0.1400 [-0.2340,0.0092] 8 | 0.12394 · 0.11429 [0.10616,0.13885] 8 |
| Q | middle_all | 19 · 16.125 [14,18] 9 | 0.0597 · -0.1307 [-0.2578,-0.0688] 9 | 0.13219 · 0.12145 [0.10222,0.14676] 8 |
| Q | birth_all | 19 · 19.000 [19,19] 1–9 | -0.0273 · -0.0000 [-0.0029,0.0034] 1 | 0.12352 · 0.12584 [0.12466,0.12672] 1 |
| Q | early_ab | 16 · 18.000 [15,22] 4–5 | -0.1385 · -0.0841 [-0.1613,0.0148] 4 | 0.10794 · 0.11757 [0.10961,0.12810] 1 |
| Q | middle_ab | 13 · 19.375 [18,22] 1 | -0.1919 · -0.0314 [-0.0631,0.0143] 1 | 0.12437 · 0.12415 [0.11868,0.12961] 5 |

### SUB_DISJOINT_MULTI (32 prompts)

| Model | Scope | Correct | Δ log P | h23 U |
|---|---|---|---|---|
| B | a | 32 · 32.000 [32,32] 1–9 | -0.1300 · -0.0035 [-0.0182,0.0092] 1 | 0.32515 · 0.35430 [0.34961,0.35973] 1 |
| B | operator | 32 · 32.000 [32,32] 1–9 | -0.0034 · 0.0008 [-0.0005,0.0038] 1 | 0.35578 · 0.35648 [0.35609,0.35714] 1 |
| B | gap | 32 · 32.000 [32,32] 1–9 | 0.0081 · 0.0032 [-0.0921,0.0425] 4 | 0.36467 · 0.35496 [0.33578,0.36624] 7 |
| B | b | 32 · 32.000 [32,32] 1–9 | -0.0279 · -0.0394 [-0.0508,-0.0268] 8 | 0.36311 · 0.34411 [0.33075,0.35633] 9 |
| B | equals | 32 · 32.000 [32,32] 1–9 | 0.0034 · -0.0316 [-0.0476,-0.0191] 9 | 0.35761 · 0.34524 [0.34011,0.34801] 9 |
| B | final | 32 · 31.875 [31,32] 2–9 | 0.1303 · -0.0345 [-0.0892,0.0375] 9 | 0.36383 · 0.33966 [0.33087,0.35096] 9 |
| B | operands_ab | 32 · 32.000 [32,32] 1–9 | -0.1603 · -0.0409 [-0.0532,-0.0195] 1 | 0.33190 · 0.34222 [0.33029,0.35691] 2 |
| B | prefix_only | 32 · 32.000 [32,32] 1–9 | -0.1688 · -0.0454 [-0.1472,0.0064] 1 | 0.32804 · 0.33883 [0.31212,0.36422] 3 |
| B | all_positions | 29 · 30.625 [29,32] 1–2 | -0.3270 · -0.1627 [-0.3408,-0.0586] 2 | 0.24204 · 0.30294 [0.27430,0.32793] 1 |
| B | early_all | 32 · 32.000 [32,32] 1–9 | -0.0369 · 0.0228 [-0.0229,0.0455] 1 | 0.34572 · 0.35840 [0.34168,0.36541] 2 |
| B | middle_all | 30 · 30.875 [29,32] 2–3 | -0.2364 · -0.1592 [-0.2757,-0.0834] 2 | 0.31156 · 0.31543 [0.28174,0.34393] 3 |
| B | birth_all | 32 · 32.000 [32,32] 1–9 | 0.1390 · -0.0266 [-0.0463,-0.0043] 9 | 0.37210 · 0.34079 [0.33766,0.34681] 9 |
| B | late_all | 32 · 32.000 [32,32] 1–9 | 0.0040 · 0.0000 [-0.0005,0.0006] 9 | 0.35649 · 0.35649 [0.35649,0.35649] 1–9 |
| B | early_ab | 32 · 32.000 [32,32] 1–9 | -0.0697 · 0.0005 [-0.0104,0.0170] 1 | 0.33830 · 0.35810 [0.34702,0.36383] 1 |
| B | middle_ab | 32 · 32.000 [32,32] 1–9 | -0.0784 · -0.0415 [-0.0532,-0.0222] 1 | 0.36157 · 0.34230 [0.33475,0.35132] 9 |
| I | a | 32 · 32.000 [32,32] 1–9 | -0.0882 · -0.0058 [-0.0140,0.0022] 1 | 0.35900 · 0.37907 [0.37457,0.38251] 1 |
| I | operator | 32 · 32.000 [32,32] 1–9 | -0.0038 · -0.0000 [-0.0030,0.0019] 1 | 0.38049 · 0.38127 [0.38052,0.38175] 1 |
| I | gap | 32 · 32.000 [32,32] 1–9 | 0.0195 · 0.0006 [-0.0278,0.0375] 7 | 0.38707 · 0.38078 [0.37183,0.38649] 9 |
| I | b | 32 · 32.000 [32,32] 1–9 | -0.0413 · -0.0365 [-0.0524,-0.0206] 3 | 0.38799 · 0.36896 [0.36466,0.37438] 9 |
| I | equals | 32 · 32.000 [32,32] 1–9 | 0.0012 · -0.0370 [-0.0603,-0.0197] 9 | 0.37935 · 0.37199 [0.36745,0.37911] 9 |
| I | final | 32 · 32.000 [32,32] 1–9 | 0.0795 · -0.0382 [-0.0856,0.0070] 9 | 0.37733 · 0.35910 [0.34183,0.37024] 9 |
| I | operands_ab | 32 · 32.000 [32,32] 1–9 | -0.1374 · -0.0413 [-0.0587,-0.0279] 1 | 0.36477 · 0.36729 [0.36021,0.37375] 4 |
| I | prefix_only | 32 · 32.000 [32,32] 1–9 | -0.1433 · -0.0478 [-0.0679,-0.0032] 1 | 0.35742 · 0.36579 [0.35732,0.37592] 2 |
| I | all_positions | 30 · 31.750 [31,32] 1 | -0.2933 · -0.1689 [-0.2208,-0.0329] 1 | 0.27562 · 0.32603 [0.30346,0.34176] 1 |
| I | early_all | 32 · 32.000 [32,32] 1–9 | -0.0659 · 0.0012 [-0.0167,0.0112] 1 | 0.36348 · 0.37963 [0.37341,0.38646] 1 |
| I | middle_all | 32 · 31.875 [31,32] 2–9 | -0.1672 · -0.1566 [-0.2049,-0.0354] 4 | 0.34310 · 0.33620 [0.32130,0.34891] 7 |
| I | birth_all | 32 · 32.000 [32,32] 1–9 | 0.1168 · -0.0174 [-0.0273,-0.0075] 9 | 0.38858 · 0.36864 [0.36341,0.37394] 9 |
| I | late_all | 32 · 32.000 [32,32] 1–9 | 0.0114 · 0.0002 [-0.0013,0.0011] 9 | 0.38125 · 0.38125 [0.38125,0.38125] 1–9 |
| I | early_ab | 32 · 32.000 [32,32] 1–9 | -0.0498 · -0.0003 [-0.0116,0.0134] 1 | 0.36550 · 0.37982 [0.37454,0.38404] 1 |
| I | middle_ab | 32 · 32.000 [32,32] 1–9 | -0.0870 · -0.0411 [-0.0522,-0.0318] 1 | 0.38665 · 0.36858 [0.36490,0.37228] 9 |
| Q | a | 20 · 19.250 [19,20] 7–9 | 0.0027 · -0.0670 [-0.0945,-0.0243] 9 | 0.05802 · 0.04800 [0.04467,0.05255] 9 |
| Q | operator | 26 · 17.500 [15,21] 9 | 0.2797 · -0.0874 [-0.1587,0.0295] 9 | 0.09653 · 0.04972 [0.03832,0.06142] 9 |
| Q | gap | 21 · 19.500 [18,20] 9 | 0.0772 · -0.0086 [-0.0397,0.0136] 9 | 0.06836 · 0.05685 [0.05342,0.06051] 9 |
| Q | b | 15 · 17.750 [16,19] 1 | -0.0557 · -0.0359 [-0.0600,-0.0089] 2 | 0.06496 · 0.06144 [0.05873,0.06854] 8 |
| Q | equals | 19 · 20.125 [18,22] 2–4 | -0.0473 · 0.0078 [-0.0069,0.0318] 1 | 0.05187 · 0.06213 [0.05978,0.06434] 1 |
| Q | final | 24 · 18.625 [16,21] 9 | 0.0914 · -0.0463 [-0.1039,0.0146] 9 | 0.05828 · 0.07931 [0.06896,0.09132] 1 |
| Q | operands_ab | 17 · 17.500 [14,19] 2–4 | -0.0485 · -0.0987 [-0.1230,-0.0499] 9 | 0.06654 · 0.05420 [0.05098,0.06135] 9 |
| Q | prefix_only | 27 · 15.500 [13,17] 9 | 0.3025 · -0.1811 [-0.2428,-0.0484] 9 | 0.12499 · 0.04937 [0.03992,0.06565] 9 |
| Q | all_positions | 27 · 15.125 [12,19] 9 | 0.3234 · -0.2210 [-0.2871,-0.0782] 9 | 0.11917 · 0.08406 [0.07184,0.09444] 9 |
| Q | early_all | 20 · 16.875 [14,19] 9 | 0.0128 · -0.1368 [-0.2356,-0.0227] 9 | 0.07462 · 0.05432 [0.04654,0.06963] 9 |
| Q | middle_all | 26 · 16.625 [14,18] 9 | 0.1966 · -0.1006 [-0.1554,-0.0535] 9 | 0.08364 · 0.08298 [0.07537,0.09227] 6 |
| Q | birth_all | 20 · 20.000 [20,20] 1–9 | -0.0149 · -0.0008 [-0.0053,0.0018] 1 | 0.05593 · 0.05691 [0.05601,0.05749] 1 |
| Q | early_ab | 21 · 18.375 [17,20] 9 | -0.0116 · -0.0871 [-0.1069,-0.0584] 9 | 0.06036 · 0.04940 [0.04657,0.05470] 9 |
| Q | middle_ab | 17 · 18.875 [16,20] 2 | -0.0562 · -0.0180 [-0.0326,0.0034] 1 | 0.06213 · 0.06175 [0.05836,0.06743] 6 |

### SUB_MULTI (28 prompts)

| Model | Scope | Correct | Δ log P | h23 U |
|---|---|---|---|---|
| B | a | 28 · 28.000 [28,28] 1–9 | -0.1377 · -0.0045 [-0.0197,0.0075] 1 | 0.32272 · 0.34995 [0.34521,0.35342] 1 |
| B | operator | 28 · 28.000 [28,28] 1–9 | -0.0037 · 0.0009 [-0.0008,0.0040] 1 | 0.35143 · 0.35206 [0.35116,0.35269] 2 |
| B | gap | 28 · 28.000 [28,28] 1–9 | 0.0165 · 0.0030 [-0.1079,0.0504] 4 | 0.36615 · 0.35256 [0.32916,0.36617] 8 |
| B | b | 28 · 28.000 [28,28] 1–9 | -0.0129 · -0.0418 [-0.0584,-0.0206] 9 | 0.37309 · 0.34097 [0.32976,0.34962] 9 |
| B | equals | 28 · 28.000 [28,28] 1–9 | 0.0062 · -0.0367 [-0.0602,-0.0227] 9 | 0.36182 · 0.34060 [0.33539,0.34609] 9 |
| B | final | 28 · 27.875 [27,28] 2–9 | 0.1471 · -0.0287 [-0.0764,0.0505] 9 | 0.37189 · 0.33253 [0.31194,0.35550] 9 |
| B | operands_ab | 28 · 28.000 [28,28] 1–9 | -0.1498 · -0.0445 [-0.0609,-0.0259] 1 | 0.34552 · 0.33940 [0.32400,0.35022] 8 |
| B | prefix_only | 28 · 28.000 [28,28] 1–9 | -0.1537 · -0.0493 [-0.1778,0.0179] 2 | 0.34310 · 0.33824 [0.31489,0.36062] 6 |
| B | all_positions | 26 · 26.500 [25,28] 2–5 | -0.2926 · -0.1729 [-0.3620,-0.0160] 2 | 0.27462 · 0.29814 [0.26249,0.34246] 2 |
| B | early_all | 28 · 28.000 [28,28] 1–9 | -0.0324 · 0.0222 [-0.0281,0.0463] 1 | 0.35548 · 0.35536 [0.34049,0.36251] 4 |
| B | middle_all | 26 · 26.875 [25,28] 2–3 | -0.1982 · -0.1646 [-0.3073,-0.0491] 3 | 0.33177 · 0.30583 [0.27254,0.34575] 8 |
| B | birth_all | 28 · 28.000 [28,28] 1–9 | 0.1526 · -0.0264 [-0.0409,-0.0057] 9 | 0.37134 · 0.33776 [0.32863,0.34608] 9 |
| B | late_all | 28 · 28.000 [28,28] 1–9 | 0.0045 · 0.0001 [-0.0004,0.0009] 9 | 0.35206 · 0.35206 [0.35206,0.35206] 1–9 |
| B | early_ab | 28 · 28.000 [28,28] 1–9 | -0.0737 · 0.0020 [-0.0081,0.0126] 1 | 0.34050 · 0.35422 [0.34336,0.35790] 1 |
| B | middle_ab | 28 · 28.000 [28,28] 1–9 | -0.0675 · -0.0458 [-0.0573,-0.0327] 1 | 0.36668 · 0.33774 [0.33078,0.34380] 9 |
| I | a | 28 · 28.000 [28,28] 1–9 | -0.0922 · -0.0056 [-0.0162,0.0039] 1 | 0.35711 · 0.37453 [0.36898,0.37977] 1 |
| I | operator | 28 · 28.000 [28,28] 1–9 | -0.0041 · 0.0002 [-0.0032,0.0022] 1 | 0.37646 · 0.37710 [0.37665,0.37779] 1 |
| I | gap | 28 · 28.000 [28,28] 1–9 | 0.0228 · 0.0027 [-0.0311,0.0439] 7 | 0.38705 · 0.37606 [0.36387,0.38419] 9 |
| I | b | 28 · 28.000 [28,28] 1–9 | -0.0308 · -0.0307 [-0.0401,-0.0145] 6 | 0.39410 · 0.36825 [0.35674,0.37953] 9 |
| I | equals | 28 · 28.000 [28,28] 1–9 | -0.0041 · -0.0427 [-0.0637,-0.0277] 9 | 0.38050 · 0.36582 [0.36041,0.37163] 9 |
| I | final | 28 · 28.000 [28,28] 1–9 | 0.0834 · -0.0374 [-0.0922,0.0158] 9 | 0.38647 · 0.35604 [0.33403,0.37137] 9 |
| I | operands_ab | 28 · 28.000 [28,28] 1–9 | -0.1278 · -0.0354 [-0.0487,-0.0164] 1 | 0.37548 · 0.36622 [0.35207,0.38205] 8 |
| I | prefix_only | 28 · 28.000 [28,28] 1–9 | -0.1275 · -0.0397 [-0.0619,0.0075] 1 | 0.37057 · 0.36357 [0.35252,0.37948] 8 |
| I | all_positions | 26 · 27.750 [27,28] 1 | -0.2828 · -0.1721 [-0.2591,-0.0321] 1 | 0.31063 · 0.32520 [0.29795,0.34208] 3 |
| I | early_all | 28 · 28.000 [28,28] 1–9 | -0.0686 · 0.0014 [-0.0201,0.0114] 1 | 0.36885 · 0.37408 [0.36942,0.38153] 1 |
| I | middle_all | 28 · 27.875 [27,28] 2–9 | -0.1441 · -0.1558 [-0.2410,-0.0379] 6 | 0.36833 · 0.33689 [0.31241,0.35458] 9 |
| I | birth_all | 28 · 28.000 [28,28] 1–9 | 0.1230 · -0.0170 [-0.0284,-0.0041] 9 | 0.38578 · 0.36518 [0.35861,0.37296] 9 |
| I | late_all | 28 · 28.000 [28,28] 1–9 | 0.0134 · 0.0002 [-0.0010,0.0013] 9 | 0.37712 · 0.37712 [0.37712,0.37712] 1–9 |
| I | early_ab | 28 · 28.000 [28,28] 1–9 | -0.0541 · 0.0002 [-0.0129,0.0151] 1 | 0.36702 · 0.37613 [0.37243,0.38023] 1 |
| I | middle_ab | 28 · 28.000 [28,28] 1–9 | -0.0763 · -0.0357 [-0.0428,-0.0237] 1 | 0.38987 · 0.36653 [0.35760,0.37878] 9 |
| Q | a | 14 · 13.125 [12,14] 6–9 | 0.0119 · -0.0615 [-0.0948,-0.0225] 9 | 0.04927 · 0.04143 [0.03873,0.04478] 9 |
| Q | operator | 21 · 11.875 [8,16] 9 | 0.2836 · -0.0831 [-0.1532,0.0362] 9 | 0.08013 · 0.04163 [0.03273,0.05018] 9 |
| Q | gap | 15 · 13.375 [12,14] 9 | 0.0701 · -0.0088 [-0.0428,0.0111] 9 | 0.05740 · 0.04782 [0.04489,0.05017] 9 |
| Q | b | 9 · 11.375 [9,13] 1–2 | -0.0598 · -0.0361 [-0.0608,-0.0076] 2 | 0.05235 · 0.05351 [0.04796,0.05807] 4 |
| Q | equals | 13 · 14.375 [13,16] 1–3 | -0.0567 · 0.0090 [-0.0095,0.0263] 1 | 0.04394 · 0.05331 [0.05079,0.05689] 1 |
| Q | final | 20 · 12.125 [9,15] 9 | 0.1182 · -0.0507 [-0.1071,0.0225] 9 | 0.04999 · 0.07128 [0.06334,0.08188] 1 |
| Q | operands_ab | 11 · 11.250 [8,13] 3–5 | -0.0441 · -0.0941 [-0.1123,-0.0391] 8 | 0.05428 · 0.04878 [0.04239,0.05335] 9 |
| Q | prefix_only | 23 · 9.500 [6,12] 9 | 0.3157 · -0.1775 [-0.2505,-0.0371] 9 | 0.10997 · 0.04455 [0.03513,0.05515] 9 |
| Q | all_positions | 23 · 8.625 [5,14] 9 | 0.3556 · -0.2256 [-0.2937,-0.0943] 9 | 0.10673 · 0.07999 [0.06148,0.09662] 9 |
| Q | early_all | 15 · 11.250 [8,14] 9 | 0.0273 · -0.1250 [-0.2310,-0.0114] 9 | 0.06336 · 0.04837 [0.04066,0.05851] 9 |
| Q | middle_all | 21 · 10.000 [7,11] 9 | 0.2086 · -0.1104 [-0.1703,-0.0629] 9 | 0.06856 · 0.07627 [0.06272,0.09002] 2 |
| Q | birth_all | 14 · 14.000 [13,15] 2–8 | -0.0169 · -0.0010 [-0.0064,0.0025] 1 | 0.04623 · 0.04776 [0.04701,0.04834] 1 |
| Q | early_ab | 15 · 12.125 [11,13] 9 | -0.0006 · -0.0790 [-0.0997,-0.0458] 9 | 0.05166 · 0.04260 [0.03814,0.04598] 9 |
| Q | middle_ab | 10 · 12.250 [9,14] 2 | -0.0651 · -0.0214 [-0.0411,0.0020] 1 | 0.04930 · 0.05385 [0.04843,0.06089] 2 |

## T4 · Certificate ledger

CERTIFIED_BEDROCK is scoped to the named panels, checkpoints and interventions. FALSE_BEDROCK_SUSPECT marks a proposed generalization contradicted by a specific comparison. OPEN_BOUNDARY marks explanations that the comparisons do not distinguish. R4 run status is separate from these finite-panel judgments.

| Claim | T1 · Check | T2 · Variation | T3 · Decisive observation | T4 |
|---|---|---|---|---|
| The largest disjoint difference U increase in B/I is at MLP 23 | 32 prompts, 12 residual df | Four SUB designs and every cut | +.30332 and +.32483 on disjoint, same step on all four | CERTIFIED_BEDROCK |
| Residual answer information transfers in both directions | Same seven labels | Strip each panel's own operand span | At y27, 23/25 and 22/25 forward, 28/28 both reverse, each depth tail 1/501 | CERTIFIED_BEDROCK |
| Every checkpoint has the same h23 increase | Same readout positions | Q has 24 layers | Q's largest increase is h20 and h23 decreases U | FALSE_BEDROCK_SUSPECT |
| A digit contrast can change the word answer while preserving the recipient code | Distinct continuation IDs, perfect native word baselines | Change code and operator, reverse direction | h23 WORD_SUB 30 and 48 versus at most one control hit, reverse 111 and 104 | CERTIFIED_BEDROCK |
| The patch only promotes digits or causes a late raw-digit takeover | Full vocabulary | Compare word and digit margins and greedy tokens | Positive word effects, no digit winners on word recipients even at y27 | FALSE_BEDROCK_SUSPECT |
| A single code-invariant abstract magnitude mediates ordinary arithmetic | Both output alphabets align | Shared span versus shared output biases | Asymmetry, context change and answer-conditioned rescue leave both explanations viable | OPEN_BOUNDARY |
| The h23 span contributes to native accuracy across codes and ADD donors rescue the measured disjoint losses | Rank six, 25 supported rows | Eight random complements and two neighboring cuts | Digit ADD 6 and 9, word ADD 20 and 21, disjoint rescue 7/7 and 5/5 | CERTIFIED_BEDROCK |
| The span is uniquely necessary for all arithmetic or recovery is universal | Digit and word panels | Change cut and checkpoint | Many predictions survive removal, y27 rescue is partial, Q h23 rescue 0/12 | FALSE_BEDROCK_SUSPECT |
| B/I ADD depends on prefix opposition under the tested edits | Eight paired seeds per schedule | Joint operands, whole prefix, all positions, middle band | Each schedule ranks strictly first from below for ADD count, log probability change and h23 U | CERTIFIED_BEDROCK |
| Middle operand deletion alone explains the full h23 reduction | Separate y23 and h23 | Middle operands versus middle all positions | Both operand-only increments fall inside their control ranges, both all-position increments fall below | FALSE_BEDROCK_SUSPECT |
| Prefix deletion necessarily crashes other arithmetic | Disjoint SUB baseline | B, I and Q | 32/32 survives in B/I and Q improves by seven | FALSE_BEDROCK_SUSPECT |
| Loss of a clean operand representation at h23 mediates the prefix effect | Upstream rerun, downstream geometry | Contrast role and band effects | No selective restoration of the downstream state during deletion | OPEN_BOUNDARY |

### What the contrasts can identify

**Arithmetic structure.** Because the centered operand span is nested in the joint span, the projector difference is itself an orthogonal projector. Its squared output is exactly the extra sum of squares. The label k is a linear combination of the operand indicators for either operator. Only departures from that linear component can enter U. A large U step locates a change in a *fraction*. The denominator can change and a feature present earlier may become easier to read. The 32-row disjoint design breaks the one-to-one mapping between minuend and answer. The high endpoint 8 still has a single realization, 9−1.

**Output format.** A digit margin can rise without producing a digit. For example, an unrelated format-dependent offset can keep all digits below the best word without changing any within-digit contrast. Similarly, code-specific readouts of a shared latent variable can use different coordinate systems. Applying a digit contrast directly in the word context tests a shared, unaligned direction at this gain. A failed patch cannot rule out every upstream representation of magnitude. Here input spelling, context, token positions and answer code change together. A stricter isolation would keep the operands fixed and vary only a counterbalanced output instruction, with held-out templates and a prespecified gain sweep.

**Projection and rescue.** The centroid span is invariant to a change of orthonormal basis within it. Removing the uncentered component also removes any other features that overlap that span. Suppose a model uses one set of directions to bias the final answer logits and uses unrelated features to compute the arithmetic. Projection can damage its answers and a true-label donor can restore them even when the computation is untouched. Equal-rank random directions need not carry the same activation energy. A rescue with the correct ADD centroid supplies answer information. A stronger test would include mismatched centroids, energy-matched projections and a donor selected independently of the recipient label.

**Opposition.** Early edits perturb many later attention reads. A downstream U change and an accuracy change can have a common upstream cause. Even a simultaneous drop cannot establish mediation without holding the intervening feature fixed or restoring it while the upstream edit remains live. Ranks here compare a specific deletion to the eight paired perturbations. Directional deletion and Gaussian perturbation are different interventions, so the ranks have no guaranteed randomization-test interpretation. The panels overlap, repeated swaps share prompts, and B and I share model ancestry.

## Reproduction and audit

The [verification directory](w13a_r4/) contains the completed snapshots and logs. The [row audit](w13a_r4/audit.py) uses only the standard library. After a stopped session, `bash w13a_r4/finish.sh` from the campaign directory checks the script and first snapshot hashes, runs missing modes with the guard, compares all three files and updates the verification lines here and in the receipt. The following recipe starts fresh.

Run in `scratch/lpi206_ml_campaign` in Bash with the pinned local snapshots, prior campaign scripts and results, the existing Aletheia virtual environment, and the same CPU layout. Each invocation rechecks the W12-A JSON, source and all four artifact hashes per model. W12-A also checks its W11-A dependencies. No GPU-idle option is used. CPU affinity below is specific to this host. Runs 2 and 3 in the recipe raise the glibc allocation thresholds to reuse large buffers. Save snapshots on the project filesystem. The first temporary copy ran out of quota after run 1. I copied the intact output to the project and verified it with `cmp` before starting run 2. Time measures guard launch through process exit, before copying or comparing the result.

```bash
set -euo pipefail
d=$(mktemp -d ./w13a-check.XXXXXXXX)
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export GOMP_CPU_AFFINITY='0-3 5-6' OMP_PROC_BIND=true
script=scripts/probe_w13a_changed_code_and_prefix_q.py
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
python3 -I -B -c 'import sys,ast,pathlib
n=sum(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(pathlib.Path(sys.argv[1]).read_text())))
print("AST Assert",n)
sys.exit(n!=0)' "$script"
TIMEFORMAT='wall %3R'
for run in 1 2 3; do
  case "$run" in
    1) flags=(-I -B);;
    2) flags=(-I -O -B);;
    3) flags=(-I -B -W error);;
  esac
  if (( run > 1 )); then export MALLOC_MMAP_THRESHOLD_=536870912 MALLOC_TRIM_THRESHOLD_=1073741824; fi
  time python3 -I -B "$guard" --exec --min-mem-gib 12 -- "$py" "${flags[@]}" "$script"
  cp w13a_results.json "$d/$run.json"
done
cmp "$d/1.json" "$d/2.json"
cmp "$d/1.json" "$d/3.json"
cmp "$d/2.json" "$d/3.json"
sha256sum "$d"/{1,2,3}.json w13a_results.json "$script" w12a_results.json
```

R4 guard-inclusive wall times — `-I -B` 638.959 s, `-I -O -B` 565.152 s, `-I -B -W error` 540.790 s.  
All three runs match byte for byte. All three pairwise `cmp` checks passed and `sha256sum` agreed. 3,833,629 bytes. AST Assert count 0.  
JSON SHA-256 `4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54`  
Probe SHA-256 `bbdf8ebac8053750a3a67d1c2fb7120061c591f1774a965f945ca1ffd4168d2a`

The probe checks all five sets of artifact hashes against W12-A. The W12-A result has SHA-256 `83bf18dd2a82f82a3f5f33bc0d4bfb8ced2d19b0387894d1c0e552c4b1d134d7`. The W13-A seed is 2101301. E1 uses NumPy's default generator. For E2, add the model letter's character code and the character code of the first letter of the receiving format. The E3 QR controls use 2101501–2101508. E4 uses 2167301–2167308 for B, 2174301–2174308 for I and 2182301–2182308 for Q. E4 stores every seed in branch order.

A separate row audit recomputed template and native counts, step differences, all 500 class-permutation null histograms and depth tails, swap eligibility, wrong-donor indexing, raw and eligible target hits, averages of the stored margins, projection ranks, ablation and recovery counts, E4 counts and mean log-probability changes, and the eight-control ranges and ranks. It also checked that late-only branches coincide at h23. The audit uses stored rows and does not independently reconstruct activations. Tables round continuous measurements. Counts and rank intervals use the original precision.

The input probe had SHA-256 `ddb7a3639b60f62f88d49aebf96e3c8903d75d4edab3c11cf2072a9adac4f52e`. The earlier run reached B layer 27 at 347.937 s and I layer 23 at 681.494 s. Those were elapsed probe milestones. The interrupted attempt contributes no R4 result.

The revised probe batches distinct causal paths across all schedules and seeds. At each depth it groups paths by the parent path and current state index. Edits share a result only with identical incoming paths, paired deletion path and seed at that node. A zero edit leaves the state unchanged. The native branch is carried through every layer. The MLP runs in chunks of 2,048 rows. Output scoring uses 768-row batches and 8,192-row vocabulary blocks, retaining the first ID on ties. Log normalizers combine FP64 block sums. All model projections and residual updates are deterministic CPU FP32. Statistics, donor estimation and log normalizers use FP64. The W8-A setup fixes six Torch threads. The first two runs each exceeded 250 seconds. The first two together used 1,204.111 seconds of guarded wall time. Even a third pass as fast as the second would bring the total to 1,769.263 seconds, before setup or analysis. Rebatching can change rounding compared with previous runs. Byte identity applies to the three runs of this revision.

| Model | Snapshot | Weight SHA-256 |
|---|---|---|
| B | `8faed761d45a263340a0528343f099c05c9a4323` | `a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796` |
| I | `989aa7980e4cf806f80c7fef2b1adb7bc71aa306` | `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` |
| Q | `060db6499f32faf8b98477b0a26969ef7d8b9987` | `88c142557820ccad55bb59756bfcfcf891de9cc6202816bd346445188a0ed342` |
| S | `f8027fd0eaeea54caa13c31d31b9fdc459c38b49` | `7aaff6661428bed033abba9522bec81938678642cca3181fe752b6ca9e1e540f` |
| H | `Hone-0-v2-600Cell-Muon-125M` | `86e87d00da339c50bf94d214690f0bdeff06d6d18e14a5eac7709ac8cb1e7e73` |

Each schedule-layer check covers all its selected nodes. Active counts negative g values with repetitions across schedules. The two errors for each experiment are the maximum relative length error and the maximum absolute cosine against the excluded directions.

| Model | Checks | Active | Nodes | E2 length | E2 cosine | E4 length | E4 cosine |
|---|---|---|---|---|---|---|---|
| B | 299 | 23819 | 28008 | 2.38e-07 | 6.52e-08 | 3.16e-07 | 3.91e-08 |
| I | 299 | 24216 | 28008 | 3.58e-07 | 6.71e-08 | 3.29e-07 | 2.93e-08 |
| Q | 259 | 21947 | 24224 | 2.38e-07 | 7.45e-08 | 2.48e-07 | 4.28e-08 |


## Appendix A · Disjoint subtraction across depth

The two transfer columns count correct predictions out of 25 and 28. ΔU is the disjoint subtraction change from the preceding cut. The JSON holds full precision for all panels.

| Model | Cut | ADD U | Disjoint U | ΔU | AS | SA |
|---|---|---|---|---|---|---|
| B | y0 | 0.000008 | 0.000002 | +0.000002 | 6 | 5 |
| B | h0 | 0.000032 | 0.000010 | +0.000008 | 4 | 7 |
| B | y1 | 0.009385 | 0.001161 | +0.001151 | 2 | 2 |
| B | h1 | 0.007228 | 0.001246 | +0.000085 | 3 | 5 |
| B | y2 | 0.006339 | 0.001198 | -0.000048 | 3 | 6 |
| B | h2 | 0.008967 | 0.001323 | +0.000125 | 2 | 2 |
| B | y3 | 0.008535 | 0.001705 | +0.000382 | 3 | 4 |
| B | h3 | 0.008590 | 0.001910 | +0.000205 | 3 | 4 |
| B | y4 | 0.008021 | 0.002484 | +0.000574 | 3 | 7 |
| B | h4 | 0.008227 | 0.002616 | +0.000131 | 5 | 6 |
| B | y5 | 0.024172 | 0.005386 | +0.002770 | 3 | 6 |
| B | h5 | 0.022823 | 0.004986 | -0.000400 | 5 | 8 |
| B | y6 | 0.046854 | 0.012465 | +0.007479 | 4 | 8 |
| B | h6 | 0.049654 | 0.011228 | -0.001237 | 3 | 7 |
| B | y7 | 0.059259 | 0.015299 | +0.004071 | 4 | 6 |
| B | h7 | 0.063898 | 0.014644 | -0.000655 | 3 | 4 |
| B | y8 | 0.068993 | 0.020420 | +0.005776 | 4 | 3 |
| B | h8 | 0.074900 | 0.023647 | +0.003227 | 2 | 7 |
| B | y9 | 0.070366 | 0.026960 | +0.003312 | 2 | 5 |
| B | h9 | 0.067383 | 0.026101 | -0.000859 | 3 | 8 |
| B | y10 | 0.073103 | 0.036035 | +0.009934 | 2 | 5 |
| B | h10 | 0.068259 | 0.037245 | +0.001210 | 5 | 6 |
| B | y11 | 0.070516 | 0.039381 | +0.002136 | 5 | 5 |
| B | h11 | 0.065616 | 0.037370 | -0.002010 | 5 | 4 |
| B | y12 | 0.066575 | 0.037214 | -0.000156 | 5 | 3 |
| B | h12 | 0.070202 | 0.037385 | +0.000170 | 6 | 5 |
| B | y13 | 0.076920 | 0.039869 | +0.002485 | 6 | 5 |
| B | h13 | 0.078597 | 0.038910 | -0.000960 | 5 | 6 |
| B | y14 | 0.079023 | 0.038597 | -0.000313 | 5 | 4 |
| B | h14 | 0.085103 | 0.040123 | +0.001526 | 6 | 5 |
| B | y15 | 0.088224 | 0.044149 | +0.004027 | 3 | 5 |
| B | h15 | 0.086432 | 0.044640 | +0.000491 | 4 | 7 |
| B | y16 | 0.092166 | 0.067492 | +0.022851 | 1 | 7 |
| B | h16 | 0.093640 | 0.066346 | -0.001146 | 0 | 6 |
| B | y17 | 0.094622 | 0.066423 | +0.000078 | 1 | 6 |
| B | h17 | 0.097165 | 0.071889 | +0.005466 | 1 | 5 |
| B | y18 | 0.096735 | 0.070374 | -0.001515 | 3 | 6 |
| B | h18 | 0.100364 | 0.072094 | +0.001720 | 3 | 6 |
| B | y19 | 0.098765 | 0.073039 | +0.000945 | 3 | 5 |
| B | h19 | 0.102802 | 0.075816 | +0.002777 | 2 | 4 |
| B | y20 | 0.118844 | 0.069768 | -0.006048 | 2 | 6 |
| B | h20 | 0.138137 | 0.068722 | -0.001046 | 2 | 6 |
| B | y21 | 0.137653 | 0.068064 | -0.000658 | 2 | 6 |
| B | h21 | 0.134328 | 0.066225 | -0.001839 | 1 | 7 |
| B | y22 | 0.069597 | 0.029850 | -0.036376 | 3 | 7 |
| B | h22 | 0.095864 | 0.054173 | +0.024323 | 4 | 6 |
| B | y23 | 0.093706 | 0.053170 | -0.001003 | 4 | 6 |
| B | h23 | 0.294778 | 0.356486 | +0.303316 | 18 | 18 |
| B | y24 | 0.295252 | 0.352299 | -0.004186 | 18 | 18 |
| B | h24 | 0.310267 | 0.397247 | +0.044947 | 21 | 22 |
| B | y25 | 0.310839 | 0.398273 | +0.001027 | 21 | 22 |
| B | h25 | 0.321643 | 0.393070 | -0.005203 | 22 | 24 |
| B | y26 | 0.320999 | 0.392317 | -0.000753 | 22 | 24 |
| B | h26 | 0.354792 | 0.410822 | +0.018505 | 23 | 28 |
| B | y27 | 0.355260 | 0.409879 | -0.000943 | 23 | 28 |
| B | h27 | 0.299270 | 0.356411 | -0.053469 | 22 | 24 |
| B | Exit | 0.299666 | 0.345872 | -0.010539 | 20 | 24 |
| I | y0 | 0.000010 | 0.000002 | +0.000002 | 4 | 7 |
| I | h0 | 0.000035 | 0.000010 | +0.000008 | 4 | 5 |
| I | y1 | 0.010150 | 0.001168 | +0.001158 | 2 | 2 |
| I | h1 | 0.008090 | 0.001252 | +0.000085 | 3 | 5 |
| I | y2 | 0.007186 | 0.001206 | -0.000046 | 3 | 5 |
| I | h2 | 0.009441 | 0.001304 | +0.000098 | 2 | 4 |
| I | y3 | 0.008995 | 0.001786 | +0.000482 | 2 | 3 |
| I | h3 | 0.009023 | 0.001983 | +0.000197 | 3 | 3 |
| I | y4 | 0.008388 | 0.002625 | +0.000642 | 3 | 5 |
| I | h4 | 0.008701 | 0.002754 | +0.000129 | 5 | 5 |
| I | y5 | 0.022758 | 0.005713 | +0.002959 | 4 | 5 |
| I | h5 | 0.021236 | 0.005450 | -0.000263 | 6 | 7 |
| I | y6 | 0.044434 | 0.013042 | +0.007593 | 4 | 7 |
| I | h6 | 0.047281 | 0.011937 | -0.001105 | 4 | 6 |
| I | y7 | 0.055992 | 0.015744 | +0.003807 | 4 | 6 |
| I | h7 | 0.060610 | 0.015158 | -0.000587 | 3 | 4 |
| I | y8 | 0.065323 | 0.020773 | +0.005615 | 2 | 4 |
| I | h8 | 0.071177 | 0.024894 | +0.004121 | 4 | 7 |
| I | y9 | 0.067730 | 0.027642 | +0.002748 | 3 | 7 |
| I | h9 | 0.063432 | 0.028397 | +0.000755 | 5 | 7 |
| I | y10 | 0.068526 | 0.035551 | +0.007155 | 3 | 8 |
| I | h10 | 0.063901 | 0.035637 | +0.000086 | 5 | 9 |
| I | y11 | 0.065162 | 0.038487 | +0.002850 | 5 | 9 |
| I | h11 | 0.061308 | 0.038117 | -0.000370 | 6 | 5 |
| I | y12 | 0.062424 | 0.038076 | -0.000041 | 6 | 4 |
| I | h12 | 0.065953 | 0.036012 | -0.002064 | 7 | 6 |
| I | y13 | 0.070465 | 0.038198 | +0.002186 | 6 | 6 |
| I | h13 | 0.073859 | 0.037768 | -0.000430 | 6 | 6 |
| I | y14 | 0.074261 | 0.037662 | -0.000106 | 6 | 5 |
| I | h14 | 0.079998 | 0.038486 | +0.000824 | 6 | 3 |
| I | y15 | 0.084370 | 0.043935 | +0.005449 | 4 | 4 |
| I | h15 | 0.085736 | 0.043828 | -0.000107 | 5 | 7 |
| I | y16 | 0.091859 | 0.065687 | +0.021859 | 3 | 8 |
| I | h16 | 0.094016 | 0.067101 | +0.001414 | 4 | 7 |
| I | y17 | 0.094905 | 0.067076 | -0.000025 | 4 | 7 |
| I | h17 | 0.097482 | 0.071119 | +0.004043 | 6 | 5 |
| I | y18 | 0.096207 | 0.069652 | -0.001467 | 6 | 6 |
| I | h18 | 0.099606 | 0.075718 | +0.006066 | 5 | 8 |
| I | y19 | 0.099343 | 0.079229 | +0.003511 | 4 | 5 |
| I | h19 | 0.103444 | 0.083826 | +0.004597 | 3 | 6 |
| I | y20 | 0.124498 | 0.075630 | -0.008196 | 1 | 5 |
| I | h20 | 0.147845 | 0.073914 | -0.001716 | 2 | 6 |
| I | y21 | 0.147793 | 0.073463 | -0.000452 | 2 | 6 |
| I | h21 | 0.142349 | 0.072969 | -0.000493 | 2 | 7 |
| I | y22 | 0.072837 | 0.029222 | -0.043747 | 3 | 7 |
| I | h22 | 0.103845 | 0.057644 | +0.028422 | 4 | 6 |
| I | y23 | 0.101224 | 0.056423 | -0.001221 | 4 | 6 |
| I | h23 | 0.312781 | 0.381250 | +0.324828 | 18 | 18 |
| I | y24 | 0.312922 | 0.376798 | -0.004452 | 17 | 19 |
| I | h24 | 0.329222 | 0.426710 | +0.049912 | 21 | 22 |
| I | y25 | 0.330042 | 0.427922 | +0.001212 | 21 | 22 |
| I | h25 | 0.338341 | 0.421612 | -0.006310 | 22 | 25 |
| I | y26 | 0.337875 | 0.421115 | -0.000497 | 22 | 25 |
| I | h26 | 0.369858 | 0.436911 | +0.015797 | 22 | 28 |
| I | y27 | 0.369978 | 0.436193 | -0.000718 | 22 | 28 |
| I | h27 | 0.316008 | 0.387324 | -0.048869 | 22 | 25 |
| I | Exit | 0.317669 | 0.380045 | -0.007278 | 22 | 24 |
| Q | y0 | 0.000667 | 0.000186 | +0.000186 | 5 | 8 |
| Q | h0 | 0.000790 | 0.000304 | +0.000118 | 4 | 8 |
| Q | y1 | 0.000533 | 0.000187 | -0.000117 | 4 | 11 |
| Q | h1 | 0.000737 | 0.000282 | +0.000095 | 10 | 10 |
| Q | y2 | 0.000848 | 0.000381 | +0.000098 | 6 | 8 |
| Q | h2 | 0.000938 | 0.000384 | +0.000003 | 8 | 10 |
| Q | y3 | 0.015685 | 0.013964 | +0.013580 | 3 | 6 |
| Q | h3 | 0.017075 | 0.015151 | +0.001186 | 5 | 6 |
| Q | y4 | 0.030124 | 0.023609 | +0.008458 | 6 | 6 |
| Q | h4 | 0.029863 | 0.025319 | +0.001710 | 8 | 6 |
| Q | y5 | 0.036420 | 0.029458 | +0.004139 | 7 | 9 |
| Q | h5 | 0.035150 | 0.029280 | -0.000178 | 6 | 7 |
| Q | y6 | 0.037234 | 0.027733 | -0.001547 | 5 | 5 |
| Q | h6 | 0.037133 | 0.023157 | -0.004576 | 7 | 5 |
| Q | y7 | 0.028750 | 0.019613 | -0.003544 | 7 | 8 |
| Q | h7 | 0.027411 | 0.018751 | -0.000862 | 5 | 6 |
| Q | y8 | 0.024532 | 0.015433 | -0.003317 | 6 | 8 |
| Q | h8 | 0.025378 | 0.014432 | -0.001001 | 7 | 10 |
| Q | y9 | 0.029205 | 0.017713 | +0.003280 | 6 | 8 |
| Q | h9 | 0.031047 | 0.017228 | -0.000484 | 5 | 8 |
| Q | y10 | 0.034932 | 0.019234 | +0.002006 | 5 | 6 |
| Q | h10 | 0.034949 | 0.020577 | +0.001343 | 6 | 4 |
| Q | y11 | 0.036097 | 0.023771 | +0.003193 | 6 | 4 |
| Q | h11 | 0.038211 | 0.028272 | +0.004502 | 5 | 4 |
| Q | y12 | 0.039519 | 0.029180 | +0.000908 | 6 | 7 |
| Q | h12 | 0.038682 | 0.029590 | +0.000410 | 8 | 4 |
| Q | y13 | 0.041867 | 0.028942 | -0.000648 | 8 | 6 |
| Q | h13 | 0.038511 | 0.028382 | -0.000561 | 3 | 5 |
| Q | y14 | 0.079053 | 0.043652 | +0.015270 | 5 | 7 |
| Q | h14 | 0.090256 | 0.035660 | -0.007992 | 6 | 5 |
| Q | y15 | 0.085282 | 0.034243 | -0.001417 | 6 | 5 |
| Q | h15 | 0.078188 | 0.030346 | -0.003897 | 3 | 5 |
| Q | y16 | 0.041068 | 0.007774 | -0.022571 | 1 | 7 |
| Q | h16 | 0.035942 | 0.008443 | +0.000669 | 8 | 11 |
| Q | y17 | 0.035899 | 0.008623 | +0.000180 | 8 | 10 |
| Q | h17 | 0.047897 | 0.014608 | +0.005985 | 4 | 8 |
| Q | y18 | 0.045814 | 0.014163 | -0.000445 | 4 | 8 |
| Q | h18 | 0.055642 | 0.019852 | +0.005690 | 4 | 8 |
| Q | y19 | 0.054203 | 0.019188 | -0.000664 | 4 | 7 |
| Q | h19 | 0.083731 | 0.029944 | +0.010756 | 12 | 15 |
| Q | y20 | 0.082257 | 0.029660 | -0.000284 | 13 | 15 |
| Q | h20 | 0.130171 | 0.057771 | +0.028111 | 15 | 18 |
| Q | y21 | 0.131832 | 0.060556 | +0.002785 | 15 | 18 |
| Q | h21 | 0.144099 | 0.068054 | +0.007497 | 17 | 18 |
| Q | y22 | 0.142890 | 0.068307 | +0.000253 | 16 | 18 |
| Q | h22 | 0.156955 | 0.067321 | -0.000986 | 18 | 18 |
| Q | y23 | 0.157344 | 0.067910 | +0.000590 | 18 | 18 |
| Q | h23 | 0.125412 | 0.056367 | -0.011543 | 16 | 19 |
| Q | Exit | 0.116186 | 0.053915 | -0.002452 | 17 | 18 |

## Appendix B · What changed at MLP 23?

The h23 step is h23 U minus y23 U. When the final position is edited at layer 23 the step includes the intervention. For earlier edits this measures how the intact MLP responds to the altered input. Control steps pair the same seeds at both cuts. These descriptive differences do not establish a causal chain from the operand tokens through this MLP to the answer.

| Model | Panel | Scope | Native step | Edited y | Edited h | Edited step | Control step mean [range] |
|---|---|---|---|---|---|---|---|
| B | ADD | a | +0.20107 | 0.08786 | 0.26375 | +0.17588 | +0.20066 [+0.19655,+0.20550] |
| B | ADD | all_positions | +0.20107 | 0.09640 | 0.20851 | +0.11211 | +0.12952 [+0.11472,+0.15377] |
| B | ADD | b | +0.20107 | 0.09555 | 0.28675 | +0.19120 | +0.19039 [+0.18559,+0.19542] |
| B | ADD | birth_all | +0.20107 | 0.10529 | 0.30783 | +0.20254 | +0.18450 [+0.17309,+0.19192] |
| B | ADD | early_ab | +0.20107 | 0.09349 | 0.26744 | +0.17396 | +0.20140 [+0.19570,+0.20923] |
| B | ADD | early_all | +0.20107 | 0.09152 | 0.26005 | +0.16853 | +0.19651 [+0.18355,+0.20906] |
| B | ADD | equals | +0.20107 | 0.09516 | 0.29030 | +0.19514 | +0.18683 [+0.18353,+0.19055] |
| B | ADD | final | +0.20107 | 0.09458 | 0.27161 | +0.17703 | +0.16285 [+0.15484,+0.17492] |
| B | ADD | gap | +0.20107 | 0.09695 | 0.29414 | +0.19719 | +0.20099 [+0.19058,+0.21479] |
| B | ADD | late_all | +0.20107 | 0.09371 | 0.29478 | +0.20107 | +0.20107 [+0.20107,+0.20107] |
| B | ADD | middle_ab | +0.20107 | 0.08820 | 0.28137 | +0.19317 | +0.19131 [+0.18663,+0.19612] |
| B | ADD | middle_all | +0.20107 | 0.08435 | 0.20484 | +0.12049 | +0.15175 [+0.14225,+0.17292] |
| B | ADD | operands_ab | +0.20107 | 0.09054 | 0.25436 | +0.16382 | +0.18998 [+0.18501,+0.19498] |
| B | ADD | operator | +0.20107 | 0.09299 | 0.29393 | +0.20094 | +0.20140 [+0.19847,+0.20413] |
| B | ADD | prefix_only | +0.20107 | 0.09173 | 0.25290 | +0.16117 | +0.18940 [+0.17908,+0.20147] |
| B | SUB_DISJOINT_MULTI | a | +0.30332 | 0.04553 | 0.32515 | +0.27962 | +0.30172 [+0.29822,+0.30593] |
| B | SUB_DISJOINT_MULTI | all_positions | +0.30332 | 0.03505 | 0.24204 | +0.20699 | +0.21005 [+0.18283,+0.23561] |
| B | SUB_DISJOINT_MULTI | b | +0.30332 | 0.05267 | 0.36311 | +0.31044 | +0.28548 [+0.27445,+0.29317] |
| B | SUB_DISJOINT_MULTI | birth_all | +0.30332 | 0.05578 | 0.37210 | +0.31631 | +0.27609 [+0.27234,+0.28067] |
| B | SUB_DISJOINT_MULTI | early_ab | +0.30332 | 0.04967 | 0.33830 | +0.28863 | +0.30313 [+0.29320,+0.30739] |
| B | SUB_DISJOINT_MULTI | early_all | +0.30332 | 0.04953 | 0.34572 | +0.29619 | +0.30073 [+0.28514,+0.30705] |
| B | SUB_DISJOINT_MULTI | equals | +0.30332 | 0.05144 | 0.35761 | +0.30617 | +0.28393 [+0.27894,+0.28733] |
| B | SUB_DISJOINT_MULTI | final | +0.30332 | 0.05281 | 0.36383 | +0.31102 | +0.26336 [+0.25373,+0.27735] |
| B | SUB_DISJOINT_MULTI | gap | +0.30332 | 0.05523 | 0.36467 | +0.30944 | +0.30255 [+0.28724,+0.31207] |
| B | SUB_DISJOINT_MULTI | late_all | +0.30332 | 0.05317 | 0.35649 | +0.30332 | +0.30332 [+0.30332,+0.30332] |
| B | SUB_DISJOINT_MULTI | middle_ab | +0.30332 | 0.05059 | 0.36157 | +0.31097 | +0.28575 [+0.27830,+0.29148] |
| B | SUB_DISJOINT_MULTI | middle_all | +0.30332 | 0.04451 | 0.31156 | +0.26705 | +0.23511 [+0.20818,+0.25885] |
| B | SUB_DISJOINT_MULTI | operands_ab | +0.30332 | 0.04607 | 0.33190 | +0.28583 | +0.28438 [+0.27248,+0.29394] |
| B | SUB_DISJOINT_MULTI | operator | +0.30332 | 0.05303 | 0.35578 | +0.30275 | +0.30327 [+0.30280,+0.30381] |
| B | SUB_DISJOINT_MULTI | prefix_only | +0.30332 | 0.04570 | 0.32804 | +0.28234 | +0.28166 [+0.25846,+0.30179] |
| I | ADD | a | +0.21156 | 0.09535 | 0.28518 | +0.18982 | +0.21097 [+0.20665,+0.21678] |
| I | ADD | all_positions | +0.21156 | 0.09876 | 0.21270 | +0.11394 | +0.12168 [+0.10736,+0.13150] |
| I | ADD | b | +0.21156 | 0.10076 | 0.29829 | +0.19753 | +0.20242 [+0.19365,+0.20993] |
| I | ADD | birth_all | +0.21156 | 0.11446 | 0.32253 | +0.20807 | +0.19470 [+0.18928,+0.20127] |
| I | ADD | early_ab | +0.21156 | 0.09859 | 0.28455 | +0.18596 | +0.21056 [+0.20299,+0.21755] |
| I | ADD | early_all | +0.21156 | 0.09231 | 0.26393 | +0.17161 | +0.20174 [+0.19636,+0.21274] |
| I | ADD | equals | +0.21156 | 0.09949 | 0.30200 | +0.20251 | +0.19601 [+0.19097,+0.20159] |
| I | ADD | final | +0.21156 | 0.10304 | 0.29054 | +0.18750 | +0.15949 [+0.15445,+0.16921] |
| I | ADD | gap | +0.21156 | 0.10529 | 0.31094 | +0.20565 | +0.20784 [+0.20331,+0.21341] |
| I | ADD | late_all | +0.21156 | 0.10122 | 0.31278 | +0.21156 | +0.21156 [+0.21156,+0.21156] |
| I | ADD | middle_ab | +0.21156 | 0.09462 | 0.29396 | +0.19933 | +0.20379 [+0.19801,+0.20957] |
| I | ADD | middle_all | +0.21156 | 0.08683 | 0.21315 | +0.12632 | +0.14468 [+0.13590,+0.16190] |
| I | ADD | operands_ab | +0.21156 | 0.09493 | 0.26810 | +0.17317 | +0.20156 [+0.18961,+0.21460] |
| I | ADD | operator | +0.21156 | 0.10049 | 0.31181 | +0.21131 | +0.21256 [+0.20959,+0.21533] |
| I | ADD | prefix_only | +0.21156 | 0.09530 | 0.26330 | +0.16800 | +0.19715 [+0.18070,+0.21372] |
| I | SUB_DISJOINT_MULTI | a | +0.32483 | 0.04946 | 0.35900 | +0.30953 | +0.32345 [+0.31972,+0.32670] |
| I | SUB_DISJOINT_MULTI | all_positions | +0.32483 | 0.04107 | 0.27562 | +0.23455 | +0.23208 [+0.20451,+0.24994] |
| I | SUB_DISJOINT_MULTI | b | +0.32483 | 0.05723 | 0.38799 | +0.33076 | +0.30869 [+0.30357,+0.31483] |
| I | SUB_DISJOINT_MULTI | birth_all | +0.32483 | 0.05847 | 0.38858 | +0.33011 | +0.30226 [+0.29654,+0.30643] |
| I | SUB_DISJOINT_MULTI | early_ab | +0.32483 | 0.05244 | 0.36550 | +0.31306 | +0.32257 [+0.31731,+0.32682] |
| I | SUB_DISJOINT_MULTI | early_all | +0.32483 | 0.05299 | 0.36348 | +0.31050 | +0.31965 [+0.31348,+0.32496] |
| I | SUB_DISJOINT_MULTI | equals | +0.32483 | 0.05443 | 0.37935 | +0.32492 | +0.30714 [+0.30260,+0.31372] |
| I | SUB_DISJOINT_MULTI | final | +0.32483 | 0.05537 | 0.37733 | +0.32196 | +0.28043 [+0.26264,+0.29346] |
| I | SUB_DISJOINT_MULTI | gap | +0.32483 | 0.05950 | 0.38707 | +0.32757 | +0.32439 [+0.31718,+0.33261] |
| I | SUB_DISJOINT_MULTI | late_all | +0.32483 | 0.05642 | 0.38125 | +0.32483 | +0.32483 [+0.32483,+0.32483] |
| I | SUB_DISJOINT_MULTI | middle_ab | +0.32483 | 0.05541 | 0.38665 | +0.33124 | +0.31014 [+0.30554,+0.31402] |
| I | SUB_DISJOINT_MULTI | middle_all | +0.32483 | 0.04970 | 0.34310 | +0.29340 | +0.25285 [+0.23319,+0.26302] |
| I | SUB_DISJOINT_MULTI | operands_ab | +0.32483 | 0.05127 | 0.36477 | +0.31350 | +0.30773 [+0.29812,+0.31375] |
| I | SUB_DISJOINT_MULTI | operator | +0.32483 | 0.05624 | 0.38049 | +0.32425 | +0.32480 [+0.32433,+0.32523] |
| I | SUB_DISJOINT_MULTI | prefix_only | +0.32483 | 0.05131 | 0.35742 | +0.30611 | +0.30634 [+0.29672,+0.31848] |
| Q | ADD | a | -0.03193 | 0.13653 | 0.10960 | -0.02692 | -0.02915 [-0.03234,-0.02616] |
| Q | ADD | all_positions | -0.03193 | 0.15411 | 0.12832 | -0.02579 | -0.01651 [-0.02090,-0.00974] |
| Q | ADD | b | -0.03193 | 0.14602 | 0.11974 | -0.02627 | -0.02887 [-0.03158,-0.02560] |
| Q | ADD | birth_all | -0.03193 | 0.15476 | 0.12352 | -0.03125 | -0.03150 [-0.03209,-0.03082] |
| Q | ADD | early_ab | -0.03193 | 0.13465 | 0.10794 | -0.02671 | -0.02833 [-0.03018,-0.02458] |
| Q | ADD | early_all | -0.03193 | 0.15460 | 0.12394 | -0.03067 | -0.02626 [-0.03359,-0.02089] |
| Q | ADD | equals | -0.03193 | 0.15562 | 0.12381 | -0.03181 | -0.02990 [-0.03369,-0.02644] |
| Q | ADD | final | -0.03193 | 0.16085 | 0.12684 | -0.03400 | -0.02470 [-0.03175,-0.02092] |
| Q | ADD | gap | -0.03193 | 0.16150 | 0.12974 | -0.03176 | -0.03145 [-0.03224,-0.03018] |
| Q | ADD | middle_ab | -0.03193 | 0.14975 | 0.12437 | -0.02538 | -0.02957 [-0.03062,-0.02700] |
| Q | ADD | middle_all | -0.03193 | 0.15938 | 0.13219 | -0.02719 | -0.02144 [-0.02874,-0.01449] |
| Q | ADD | operands_ab | -0.03193 | 0.12914 | 0.10703 | -0.02211 | -0.02617 [-0.02919,-0.02231] |
| Q | ADD | operator | -0.03193 | 0.20846 | 0.16868 | -0.03978 | -0.02908 [-0.03210,-0.02596] |
| Q | ADD | prefix_only | -0.03193 | 0.15372 | 0.12782 | -0.02590 | -0.02388 [-0.03004,-0.01961] |
| Q | SUB_DISJOINT_MULTI | a | -0.01154 | 0.06987 | 0.05802 | -0.01186 | -0.01034 [-0.01163,-0.00798] |
| Q | SUB_DISJOINT_MULTI | all_positions | -0.01154 | 0.13166 | 0.11917 | -0.01249 | -0.00012 [-0.00780,+0.00539] |
| Q | SUB_DISJOINT_MULTI | b | -0.01154 | 0.07625 | 0.06496 | -0.01129 | -0.01019 [-0.01185,-0.00817] |
| Q | SUB_DISJOINT_MULTI | birth_all | -0.01154 | 0.06716 | 0.05593 | -0.01122 | -0.01135 [-0.01170,-0.01105] |
| Q | SUB_DISJOINT_MULTI | early_ab | -0.01154 | 0.07327 | 0.06036 | -0.01291 | -0.00938 [-0.01107,-0.00726] |
| Q | SUB_DISJOINT_MULTI | early_all | -0.01154 | 0.08862 | 0.07462 | -0.01400 | -0.00642 [-0.01031,-0.00423] |
| Q | SUB_DISJOINT_MULTI | equals | -0.01154 | 0.06244 | 0.05187 | -0.01057 | -0.01021 [-0.01235,-0.00597] |
| Q | SUB_DISJOINT_MULTI | final | -0.01154 | 0.06784 | 0.05828 | -0.00956 | -0.00534 [-0.01170,-0.00203] |
| Q | SUB_DISJOINT_MULTI | gap | -0.01154 | 0.08292 | 0.06836 | -0.01455 | -0.01164 [-0.01221,-0.01066] |
| Q | SUB_DISJOINT_MULTI | middle_ab | -0.01154 | 0.07271 | 0.06213 | -0.01057 | -0.01105 [-0.01331,-0.00942] |
| Q | SUB_DISJOINT_MULTI | middle_all | -0.01154 | 0.09383 | 0.08364 | -0.01019 | -0.00461 [-0.01030,+0.00359] |
| Q | SUB_DISJOINT_MULTI | operands_ab | -0.01154 | 0.07828 | 0.06654 | -0.01175 | -0.00910 [-0.01121,-0.00580] |
| Q | SUB_DISJOINT_MULTI | operator | -0.01154 | 0.11365 | 0.09653 | -0.01711 | -0.01002 [-0.01229,-0.00759] |
| Q | SUB_DISJOINT_MULTI | prefix_only | -0.01154 | 0.14589 | 0.12499 | -0.02089 | -0.00753 [-0.00985,-0.00166] |
