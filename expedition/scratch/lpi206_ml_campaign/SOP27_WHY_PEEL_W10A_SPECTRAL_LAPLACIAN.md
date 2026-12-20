# W10-A · How much of the digit curve is already in the embedding table?

LPI-210 · Peel 3 · 20 December 2026 · [W9-A](SOP27_WHY_PEEL_W9A_CAUSAL_SPLIT_AND_NUMBERLINE.md) · [Probe](scripts/probe_w10a_spectral_laplacian_peel.py) · [Full precision](w10a_results.json) · [Receipt](RECEIPT_W10A.md)

**The digit curve is already shared at lookup.** Before attention, the seven cross-family comparisons span R² = 0.813055–0.988737, each p = 1/501. They use the same digit IDs in both frames. Native middle fits span 0.841135–0.958900 across 14 pair–frame cells, again all p = 1/501. The stack changes the shape. At the actual head input the range widens to 0.548127–0.947624.

**The transfer test fails.** With 0 paired to a through 9 paired to j, the best native middle fit within a model is 0.616496. Across families it is 0.636850. Both reach p = 1/501. None of the 50 model–frame pairings reaches 0.80. A reliable correspondence can leave a large geometric residual.

**The open/cyclic split also fails.** At native middle depth P3 beats both cycles in 8/10 digit and 9/10 lowercase cells. A cycle beats P3 in 6/10 weekday and 3/10 month cells. Only 3/10 weekdays and 6/10 months have a mean wrap ratio below one. Of 40 paired P3 versus best-cycle contrasts, only B Input lowercase passes nominal two-sided .05. None of the 40 endpoint gap tests passes. Treat the wins as descriptive. Month distances carry more circular order than their top-three shape suggests.

## T1 · Scope and token audit

Q, B and I denote Qwen2.5-0.5B, Qwen2.5-1.5B and Qwen2.5-1.5B-Instruct. S denotes SmolLM2-360M and H denotes Hone-0-v2-600Cell-Muon-125M. The exact [W9-A probe](scripts/probe_w9a_causal_opposition_and_numberline.py), reference JSON and W8-A dependencies are hash-checked. The probe matches snapshot paths, cache blob IDs or local weight digest, tokenizer and config hashes, middle windows, sampled calls and Input digit encodings. It computes fresh FP32 states in a compact prefix tree. Changed matrix batch dimensions account for possible rounding differences. Against W9-A Input D1, maximum absolute cross-family middle R² discrepancy is 2.312 × 10⁻⁷ or less. All five native middle log1p distance correlations match exactly.

For each of `Input: ` and `Item: `, append the literal item, without a chat template or special tokens. Counts below are target pieces by item in natural order, starting Monday or January. Each character represents one count. “1 each” applies to the entire panel. The two frames give identical counts and final token IDs. Add three prefix tokens for D1 and for all Hone panels, two for the other framed cells. Spaces may belong to the target token. Total lengths, pieces, offsets and IDs are in `models.<key>.tokens`.

| Panel | Q, B, I | S | H | Single-token framed targets |
| --- | --- | --- | --- | --- |
| D1 · 0–9 | 1 each | 1 each | 1 each | 100/100 |
| A10 · a–j | 1 each | 1 each | 1 each | 100/100 |
| U10 · A–J | 1 each | 1 each | 1 each | 100/100 |
| DAYS · full | 1 each | 1 each | 3343331 | 58/70 |
| DAYS3 · Mon–Sun | 1 each | 1212111 | 1222211 | 58/70 |
| MONTHS · full | 1 each | 1 each | 1 each | 120/120 |
| MONTHS3 · Jan–Dec | 1 each | 1 each | 111212112111 | 114/120 |

The readout always follows the last actual token. W is its exact raw table row, before even Hone’s input norm. Bare panels additionally look up the last token of the unprefixed spelling. Bare Hone months split, motivating the extra MONTHS3 check. Hone framed DAYS has only three distinct final pieces, “ay”, “day” and “ĠSunday”. Its static cloud has rank at most two. Bare Hone Monday and Sunday both end in “ay”, giving wrap zero by construction. Multi-piece lookups cannot identify whole-word geometry. Token count is constant for framed digits and letters, while lexical frequency, whitespace conventions, word length in calendar panels and other associations remain uncontrolled.

**Single-token sensitivity.** Excluding H leaves 6/8 weekday cycle wins and 3/8 wraps below one. Among the three Qwen–Smol pairs, weekday middle R² spans 0.717162–0.902675 across both frames, upper p ≤ 3/501. On DAYS3 even the six clean Qwen cells favor P3. All full months are clean. In the optional short-month panel no framed middle wrap is below one. Shortening a word changes its lexical associations too.

## T2 · What is being compared?

For zero-based k, the five fixed templates are k, log(1+k), the three cosines cos(jπ(k+½)/N) for j = 1, 2, 3, the circle (cos θ, sin θ) with θ = 2πk/N, and that circle with cos 2θ appended. All clouds are centered and divided by their Frobenius norm. There is no learned spacing, phase search or axis rescaling of templates. C3 chooses one member of a degenerate harmonic pair. Its shape can depend on the calendar origin.

For normalized A and B, pad missing columns with zeros. Expanding the squared error and maximizing the trace by SVD gives **R² = 1 − min ‖A − BQ‖² = 2‖AᵀB‖_* − 1**. Q may reflect. This W9-A score can be negative. The main comparison uses PCA scores U₃√Λ₃. Full R² uses the entire centered cloud via its Gram factor. U3_R2 gives each nonzero leading axis equal weight, dropping eigenvalues ≤ 10⁻¹³ of the largest. Distance ρ uses average ranks of Euclidean upper triangles, full and top-three separately. Normalized distances are rounded to 12 decimals for ties. Alignment uses the same items for fitting and evaluation.

A rank-one template can capture at most 2√s₁ − 1 on this scale, where s₁ is the leading variance fraction of the normalized comparison cloud. Indeed its nuclear overlap is bounded by the cloud's largest singular value. Hence a log line can lead on distance ranks and trail on R². Even rank-matched competitors can overlap substantially. For N = 10 the exact template wrap ratios are 1.175964 for P3, 0.309017 for C2 and 0.463525 for C3, rounded. The observed ratio uses full distances d(0,N−1)/d(0,⌊N/2⌋), averaged after division across calls. The accompanying gap test uses the difference of those distances, defined even when shuffled endpoints have identical embeddings.

**Null.** The JSON stores identity and 500 PCG64 permutations per N, seed 2101001 + N. Relabel the template or right cloud, refit the rotation, and reuse the draw across depths and contrasts. Endpoint tests relabel items. For direct differences reselect the better cycle on every draw after depth aggregation. Upper p = (1 + inclusive exceedances)/501 with tolerance 10⁻¹². Two-sided p₂ doubles the smaller inclusive tail, capped at one. These are Monte Carlo correspondence tests. They do not exhaust all permutations, estimate a probability of a true topology or correct for multiple comparisons. Paired difference tests compare to shuffled labels, without assuming equally distributed templates. Repeated checkpoints, frames, calls and dyads are dependent.

### Five-template competition at native middle depth

Each entry is the mean of ten model–frame scores followed by the count with upper p < .05. “P3 wins” compares only with C2 and C3, strictly. D1 full-distance log1p ρ spans 0.864659–0.945598, p = 1/501 throughout. Its mean 0.917 exceeds P3’s 0.634. Full R² favors P3 over both cycles for all weekdays, while equal-axis U₃ favors P3 in all ten months. Month full-distance ranks favor a cycle in nine cells. This sensitivity rules out a metric-independent bifurcation.

| Panel | Measure | L1 | L_log | P3 | C2 | C3 | P3 wins |
| --- | --- | --- | --- | --- | --- | --- | --- |
| D1 | pc3_R2 | 0.300 (10) | 0.341 (10) | 0.624 (10) | 0.534 (10) | 0.563 (10) | 8 |
| D1 | full_R2 | 0.022 (10) | 0.052 (10) | 0.437 (10) | 0.239 (10) | 0.388 (10) | 10 |
| D1 | full_rho | 0.727 (10) | 0.917 (10) | 0.634 (10) | 0.445 (10) | 0.398 (10) | 10 |
| D1 | pc3_rho | 0.719 (10) | 0.920 (10) | 0.637 (10) | 0.458 (10) | 0.411 (10) | 10 |
| D1 | U3_R2 | 0.134 (10) | 0.143 (10) | 0.599 (10) | 0.500 (10) | 0.551 (10) | 8 |
| A10 | pc3_R2 | -0.005 (8) | 0.039 (8) | 0.295 (6) | 0.123 (2) | 0.072 (0) | 9 |
| A10 | full_R2 | -0.228 (6) | -0.210 (7) | 0.247 (8) | 0.009 (4) | 0.186 (2) | 10 |
| A10 | full_rho | 0.311 (6) | 0.279 (2) | 0.317 (4) | 0.131 (4) | 0.080 (0) | 10 |
| A10 | pc3_rho | 0.358 (9) | 0.354 (2) | 0.343 (4) | 0.156 (6) | 0.083 (0) | 10 |
| A10 | U3_R2 | 0.011 (9) | 0.038 (9) | 0.320 (7) | 0.158 (7) | 0.100 (0) | 9 |
| U10 | pc3_R2 | 0.046 (10) | 0.079 (9) | 0.234 (5) | 0.103 (7) | 0.091 (0) | 10 |
| U10 | full_R2 | -0.211 (8) | -0.196 (8) | 0.239 (7) | 0.009 (7) | 0.185 (2) | 10 |
| U10 | full_rho | 0.388 (8) | 0.348 (4) | 0.316 (7) | 0.141 (7) | 0.124 (0) | 10 |
| U10 | pc3_rho | 0.417 (10) | 0.382 (5) | 0.334 (8) | 0.147 (7) | 0.123 (0) | 10 |
| U10 | U3_R2 | 0.055 (10) | 0.074 (10) | 0.260 (5) | 0.127 (8) | 0.116 (0) | 10 |
| DAYS | pc3_R2 | 0.117 (7) | 0.057 (2) | 0.676 (8) | 0.532 (8) | 0.634 (8) | 4 |
| DAYS | full_R2 | -0.023 (7) | -0.067 (2) | 0.588 (8) | 0.347 (8) | 0.552 (8) | 10 |
| DAYS | full_rho | 0.605 (8) | 0.414 (5) | 0.546 (8) | 0.474 (8) | 0.332 (8) | 6 |
| DAYS | pc3_rho | 0.562 (8) | 0.402 (7) | 0.511 (8) | 0.447 (8) | 0.338 (8) | 4 |
| DAYS | U3_R2 | 0.067 (7) | 0.056 (4) | 0.666 (8) | 0.475 (8) | 0.618 (7) | 6 |
| MONTHS | pc3_R2 | -0.116 (8) | -0.193 (0) | 0.505 (8) | 0.445 (8) | 0.427 (8) | 7 |
| MONTHS | full_R2 | -0.281 (6) | -0.322 (0) | 0.259 (8) | 0.119 (8) | 0.262 (8) | 5 |
| MONTHS | full_rho | 0.266 (8) | 0.233 (2) | 0.318 (8) | 0.391 (8) | 0.206 (8) | 1 |
| MONTHS | pc3_rho | 0.306 (8) | 0.250 (3) | 0.338 (8) | 0.435 (8) | 0.236 (8) | 1 |
| MONTHS | U3_R2 | -0.070 (8) | -0.117 (8) | 0.518 (9) | 0.425 (8) | 0.431 (8) | 10 |
| DAYS3 | pc3_R2 | -0.001 (0) | -0.088 (0) | 0.619 (7) | 0.394 (7) | 0.388 (2) | 10 |
| DAYS3 | full_R2 | -0.127 (0) | -0.169 (0) | 0.504 (8) | 0.265 (4) | 0.472 (2) | 10 |
| DAYS3 | full_rho | 0.381 (7) | 0.257 (0) | 0.417 (7) | 0.309 (7) | 0.123 (1) | 7 |
| DAYS3 | pc3_rho | 0.421 (8) | 0.311 (2) | 0.424 (8) | 0.264 (6) | 0.093 (2) | 7 |
| DAYS3 | U3_R2 | 0.020 (6) | -0.024 (1) | 0.620 (7) | 0.345 (6) | 0.366 (2) | 10 |
| MONTHS3 | pc3_R2 | -0.028 (8) | -0.119 (6) | 0.338 (8) | 0.292 (8) | 0.323 (8) | 5 |
| MONTHS3 | full_R2 | -0.275 (8) | -0.312 (7) | 0.158 (8) | -0.007 (8) | 0.158 (8) | 5 |
| MONTHS3 | full_rho | 0.294 (8) | 0.164 (1) | 0.250 (8) | 0.227 (8) | 0.117 (1) | 7 |
| MONTHS3 | pc3_rho | 0.321 (8) | 0.221 (5) | 0.291 (8) | 0.272 (8) | 0.194 (8) | 6 |
| MONTHS3 | U3_R2 | -0.079 (8) | -0.135 (6) | 0.326 (8) | 0.261 (8) | 0.314 (8) | 5 |

## T2–T3 · From lookup to the head

W and h₀ are raw lookup and post-block zero. The next four rows use every middle call, with h = x+a+m and off the local edit. Last is the final block residual. Exit is the input to the language head after final RMS normalization, including Hone’s product-key memory mixture before that norm. Hone uses six physical blocks twice with step modulation. The middle windows are Q 4–19, B/I 4–23, S 5–26 and H 2–9, inclusive. Cross-model means integrate the score over overlapping equal-length call intervals on a common normalized middle window, as in W9-A.

Template columns and wrap average ten cells. The two count columns for these metrics have denominator ten. Cross R² averages the seven cross-family pairs in each frame, with the adjacent count out of 14. W repeats five unique clouds and seven unique pairs. The aggregate uses equal checkpoint weights, so Qwen has three seats.

| Panel | Stage | P3 | C2 | C3 | P3 wins | Wrap | Below 1 | Cross R² | p < .05 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| D1 | W | 0.720 | 0.627 | 0.714 | 2 | 1.025 | 2 | 0.906 | 14 |
| D1 | h₀ | 0.721 | 0.610 | 0.672 | 8 | 1.057 | 2 | 0.843 | 14 |
| D1 | x | 0.625 | 0.541 | 0.569 | 8 | 1.033 | 3 | 0.903 | 14 |
| D1 | x+a | 0.627 | 0.541 | 0.568 | 8 | 1.033 | 2 | 0.902 | 14 |
| D1 | h | 0.624 | 0.534 | 0.563 | 8 | 1.035 | 2 | 0.899 | 14 |
| D1 | off | 0.624 | 0.534 | 0.562 | 8 | 1.035 | 2 | 0.899 | 14 |
| D1 | last | 0.472 | 0.373 | 0.393 | 8 | 1.023 | 5 | 0.819 | 14 |
| D1 | Exit | 0.442 | 0.361 | 0.384 | 8 | 0.973 | 6 | 0.797 | 14 |
| A10 | W | 0.297 | 0.225 | 0.174 | 8 | 1.017 | 2 | 0.456 | 10 |
| A10 | h₀ | 0.267 | 0.192 | 0.087 | 6 | 1.087 | 2 | 0.648 | 14 |
| A10 | x | 0.308 | 0.135 | 0.078 | 9 | 1.060 | 1 | 0.660 | 14 |
| A10 | x+a | 0.305 | 0.132 | 0.074 | 10 | 1.062 | 1 | 0.655 | 14 |
| A10 | h | 0.295 | 0.123 | 0.072 | 9 | 1.059 | 1 | 0.634 | 14 |
| A10 | off | 0.294 | 0.123 | 0.073 | 9 | 1.060 | 1 | 0.634 | 14 |
| A10 | last | 0.024 | -0.136 | -0.055 | 6 | 1.040 | 2 | 0.473 | 11 |
| A10 | Exit | 0.049 | -0.189 | -0.122 | 9 | 1.073 | 2 | 0.632 | 14 |
| U10 | W | 0.278 | 0.311 | 0.184 | 2 | 1.041 | 0 | 0.536 | 12 |
| U10 | h₀ | 0.250 | 0.176 | 0.043 | 8 | 1.102 | 0 | 0.579 | 10 |
| U10 | x | 0.243 | 0.113 | 0.094 | 10 | 1.086 | 1 | 0.655 | 14 |
| U10 | x+a | 0.242 | 0.104 | 0.086 | 10 | 1.089 | 0 | 0.664 | 14 |
| U10 | h | 0.234 | 0.103 | 0.091 | 10 | 1.081 | 1 | 0.649 | 14 |
| U10 | off | 0.231 | 0.101 | 0.088 | 10 | 1.082 | 1 | 0.652 | 14 |
| U10 | last | 0.048 | -0.029 | 0.091 | 3 | 0.956 | 9 | 0.349 | 7 |
| U10 | Exit | 0.066 | -0.053 | -0.051 | 9 | 1.014 | 4 | 0.689 | 14 |
| DAYS | W | 0.759 | 0.486 | 0.694 | 10 | 1.066 | 2 | 0.580 | 6 |
| DAYS | h₀ | 0.708 | 0.529 | 0.726 | 5 | 0.971 | 8 | 0.504 | 5 |
| DAYS | x | 0.675 | 0.531 | 0.631 | 5 | 1.023 | 3 | 0.564 | 9 |
| DAYS | x+a | 0.677 | 0.533 | 0.632 | 5 | 1.023 | 3 | 0.571 | 10 |
| DAYS | h | 0.676 | 0.532 | 0.634 | 4 | 1.024 | 3 | 0.581 | 10 |
| DAYS | off | 0.676 | 0.532 | 0.633 | 4 | 1.024 | 3 | 0.582 | 9 |
| DAYS | last | 0.718 | 0.429 | 0.567 | 10 | 1.202 | 3 | 0.650 | 11 |
| DAYS | Exit | 0.649 | 0.378 | 0.587 | 7 | 1.257 | 3 | 0.587 | 10 |
| MONTHS | W | 0.523 | 0.572 | 0.475 | 2 | 0.860 | 8 | 0.631 | 14 |
| MONTHS | h₀ | 0.573 | 0.569 | 0.548 | 4 | 0.952 | 8 | 0.579 | 14 |
| MONTHS | x | 0.527 | 0.462 | 0.443 | 7 | 0.984 | 6 | 0.627 | 14 |
| MONTHS | x+a | 0.529 | 0.462 | 0.445 | 7 | 0.984 | 6 | 0.632 | 14 |
| MONTHS | h | 0.505 | 0.445 | 0.427 | 7 | 0.981 | 6 | 0.617 | 14 |
| MONTHS | off | 0.505 | 0.445 | 0.428 | 7 | 0.981 | 6 | 0.617 | 14 |
| MONTHS | last | 0.075 | 0.125 | 0.054 | 1 | 0.951 | 5 | 0.641 | 13 |
| MONTHS | Exit | 0.079 | 0.130 | 0.041 | 2 | 0.912 | 10 | 0.671 | 14 |

**What changes with depth?** D1 full-distance log1p ρ already spans 0.882412–0.948955 at W, all p = 1/501. Yet four of five W clouds favor C3 over P3, including B at 0.803611 versus 0.801697, both p = 1/501. The mean P3 score barely changes at h₀, while C3 falls. Lowercase cross-family agreement rises from 0.456 to 0.648 at h₀ while P3 falls from 0.297 to 0.267. For months B starts at C2 = 0.752531 (1/501), wrap 0.768391. At Exit all ten month ratios are below one, but mean C2 is only 0.130. A short closing edge alone is weak evidence for a circle.

### Can a digit be exchanged for a letter?

Rows pair each digit cloud with each lowercase cloud in the same frame, including both directions across checkpoints. Stage ranges give counts at p = 1/501 in parentheses, out of 10, 12 and 28 respectively. The following matrix gives every native middle R² with upper p numerator. Among all nine sampled native calls, W, Exit and the four middle summaries, the largest score is 0.721022 for Item H digits to Q letters at the 2/8 sample (1/501).

| Stage | Same checkpoint | Qwen siblings | Different families |
| --- | --- | --- | --- |
| W | 0.2109–0.4784 (0) | 0.1613–0.4156 (0) | 0.1807–0.5071 (0) |
| h₀ | 0.3386–0.7146 (2) | 0.4086–0.4961 (0) | 0.2526–0.6128 (4) |
| x | 0.3319–0.6159 (3) | 0.3143–0.5310 (0) | 0.2448–0.6674 (4) |
| x+a | 0.3229–0.6155 (3) | 0.3048–0.5320 (0) | 0.2415–0.6631 (4) |
| h | 0.3110–0.6165 (2) | 0.2929–0.5213 (0) | 0.2270–0.6368 (3) |
| off | 0.3100–0.6173 (2) | 0.2934–0.5240 (0) | 0.2255–0.6378 (3) |
| last | -0.1987–0.4727 (0) | -0.2323–0.5328 (1) | -0.1189–0.6829 (2) |
| Exit | -0.0098–0.5467 (0) | -0.0226–0.6014 (0) | 0.0266–0.5718 (0) |

| Frame | Digit model | Letters Q | Letters B | Letters I | Letters S | Letters H |
| --- | --- | --- | --- | --- | --- | --- |
| Input | Q | 0.5573 (1) | 0.3298 (14) | 0.3626 (9) | 0.3952 (11) | 0.4610 (3) |
| Input | B | 0.4582 (3) | 0.3139 (16) | 0.3488 (13) | 0.3187 (21) | 0.3498 (17) |
| Input | I | 0.4637 (2) | 0.2929 (20) | 0.3341 (16) | 0.3156 (20) | 0.3704 (12) |
| Input | S | 0.5301 (2) | 0.3173 (19) | 0.3711 (11) | 0.3875 (10) | 0.4193 (7) |
| Input | H | 0.5409 (1) | 0.2811 (19) | 0.3218 (14) | 0.3851 (8) | 0.5590 (2) |
| Item | Q | 0.6165 (1) | 0.4932 (4) | 0.4847 (4) | 0.3140 (17) | 0.3623 (17) |
| Item | B | 0.5213 (2) | 0.4006 (9) | 0.3867 (14) | 0.2373 (42) | 0.3016 (41) |
| Item | I | 0.5111 (2) | 0.3847 (11) | 0.3712 (15) | 0.2270 (48) | 0.3060 (38) |
| Item | S | 0.5873 (1) | 0.4588 (5) | 0.4509 (6) | 0.3110 (21) | 0.3995 (14) |
| Item | H | 0.6368 (1) | 0.4666 (4) | 0.4684 (4) | 0.3126 (18) | 0.5245 (3) |

## T3 · Does the negative response sharpen the curve?

At each observed call write y = x+a, m = f(y), b = f(x), g = ⟨m−b,a⟩/‖a‖² and q = min(0,g)a. The function f includes post-attention normalization. The off state is h−q. This removes the negative parallel component of the response while leaving positive and perpendicular components intact. FP32 residual additions are checked exactly. Gains, edits and geometry use FP64. No edit is propagated to later calls.

Entries give mean changes in PC-score R², then counts of positive changes and paired p₂ < .05 out of ten. Attention measures y−x in score space, MLP measures h−y. Off − native measures deletion, so the contribution of restoring q has the opposite sign.

| Panel | Target | Attention | MLP | Off − pre | Off − native |
| --- | --- | --- | --- | --- | --- |
| D1 | P3 | +0.00192 (10, 0) | -0.00332 (3, 2) | -0.00328 (3, 2) | +0.00005 (7, 1) |
| D1 | C2 | -0.00032 (5, 0) | -0.00637 (1, 4) | -0.00644 (1, 4) | -0.00007 (3, 0) |
| D1 | C3 | -0.00021 (6, 0) | -0.00588 (3, 5) | -0.00593 (3, 5) | -0.00005 (4, 0) |
| A10 | P3 | -0.00317 (4, 0) | -0.01023 (0, 0) | -0.01080 (1, 0) | -0.00057 (3, 1) |
| A10 | C2 | -0.00304 (4, 1) | -0.00809 (2, 1) | -0.00842 (2, 0) | -0.00032 (4, 0) |
| A10 | C3 | -0.00329 (3, 0) | -0.00280 (3, 0) | -0.00180 (3, 0) | +0.00101 (7, 0) |
| U10 | P3 | -0.00117 (5, 0) | -0.00738 (2, 0) | -0.01061 (2, 0) | -0.00323 (2, 1) |
| U10 | C2 | -0.00830 (2, 0) | -0.00105 (4, 1) | -0.00300 (4, 1) | -0.00195 (4, 0) |
| U10 | C3 | -0.00787 (1, 0) | +0.00493 (6, 0) | +0.00244 (6, 0) | -0.00249 (3, 1) |
| DAYS | P3 | +0.00237 (8, 0) | -0.00090 (4, 0) | -0.00087 (4, 0) | +0.00003 (5, 2) |
| DAYS | C2 | +0.00247 (6, 0) | -0.00119 (2, 0) | -0.00129 (2, 0) | -0.00010 (4, 0) |
| DAYS | C3 | +0.00088 (6, 1) | +0.00173 (7, 0) | +0.00067 (7, 0) | -0.00105 (4, 2) |
| MONTHS | P3 | +0.00198 (7, 1) | -0.02402 (0, 8) | -0.02422 (0, 8) | -0.00020 (2, 0) |
| MONTHS | C2 | -0.00019 (6, 2) | -0.01654 (0, 5) | -0.01655 (0, 5) | -0.00001 (6, 0) |
| MONTHS | C3 | +0.00208 (9, 2) | -0.01734 (0, 6) | -0.01680 (0, 5) | +0.00054 (6, 1) |

The digit P3 loss concentrates in S, with MLP changes −0.013741 on Input and −0.013844 on Item (p₂ = 4/501 and 2/501). Q Input instead gains 0.006967 (232/501). For lowercase the MLP weakens P3 in all ten cells, though no paired change reaches .05. For months it weakens all three spectral fits in all ten cells. Deleting q scarcely moves the mean month C2 loss. On S weekdays deleting q changes P3 by −0.001279 on Input (6/501) and +0.005089 on Item (12/501). The local intervention has no uniform sharpening sign.

## T4 · SOP-27 certificate ledger

Certification is limited to identities and deductions on the pinned finite observations. The numerical tables inherit the scope of the corresponding row. The [SOP-27 sieve](SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md) requires separate evidence for training mechanisms and population claims.

| Claim | T1 check | T2 swap | T3 intervention or null | T4 verdict |
| --- | --- | --- | --- | --- |
| P3 and C2 are Laplacian modes | Path and cycle edge incidence Grams, N = 7, 10, 12 | Eigenvalues 2−2cos(jπ/N) and 2−2cos(2π/N) | Substitution by cosine addition, reflected endpoints or periodic closure. Maximum residual < 10⁻¹³. No statistical null | CERTIFIED_BEDROCK for the templates. cos 2u = 2cos²u−1 fixes the P3 parabola |
| The specified digit alignment requires a transformer call at inference | One target token throughout | All seven cross-family W fits exceed 0.80 | Minimum IH 0.8130546704811648, p = 1/501 | FALSE_BEDROCK_SUSPECT. The raw table suffices on this battery |
| D1 and A10 always have the same curve above 0.80 | Shared single-token coverage | Within maximum 0.616496 and cross-family maximum 0.636850 at native middle | Both upper p = 1/501. Every middle comparison misses the threshold | FALSE_BEDROCK_SUSPECT |
| Open panels must prefer P3 | H Input D1 has wrap 0.96796 | P3 0.4990, C2 0.5464, each 1/501 | Difference to best cycle p₂ = 420/501. Full R² reverses the ranking | FALSE_BEDROCK_SUSPECT for strict ordering. No significant reversal claimed |
| Cyclic panels must prefer a cycle and wrap | B Item DAYS, one piece each | P3 0.8788, C3 0.7376, both 1/501 | Wrap 1.16941, gap p₂ = 226/501. Difference p₂ = 198/501 | FALSE_BEDROCK_SUSPECT even after excluding split words |
| A shared last piece can force a zero endpoint distance | Bare H Monday and Sunday end in “ay” | Same ID gives equal raw rows | Thursday ends in “day”, denominator positive. Identity needs no p | CERTIFIED_BEDROCK for this lookup. A zero endpoint distance need not encode a cycle |
| Removing q removes exactly the negative parallel response | Nonzero attention norms, recorded gains | Dot the edited response with a | ⟨m−b−q,a⟩ = max(g,0)‖a‖² by subtraction | CERTIFIED_BEDROCK for this projection |
| MLP or q always sharpens the appropriate template | S digit MLP decreases P3 in both frames | Month C2 falls 10/10, five nominal paired passes | S weekday P3 deletion changes sign across frames, p₂ = 6/501 and 12/501 | FALSE_BEDROCK_SUSPECT for a universal sign |
| All ordered concepts share a learned graph operator, or co-occurrence alone generated it | Five checkpoints, three families | Letters, case and calendar swaps alter fits | No training intervention, independent notation transfer or held-out alignment | OPEN_BOUNDARY. Lookup establishes availability at inference only |
| True calendar topology, abstract magnitude or behavioral use | Tokenization and origin effects persist | PC, full and rank tests disagree | No cyclic shift control, downstream replay or decoding test | OPEN_BOUNDARY |

## Numeric appendix · Native middle witnesses

Parentheses on templates are upper p numerators over 501. Parentheses on the P3 margin and the last column are paired two-sided numerators over 501 for the margin and endpoint gap. Margins come from unrounded scores.

| Panel | Frame | Model | P3 | C2 | C3 | P3 − best cycle | Wrap | Gap p₂ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| D1 | Input | Q | 0.5964 (1) | 0.5663 (1) | 0.5222 (1) | 0.0301 (406) | 1.00130 | 480 |
| D1 | Input | B | 0.7265 (1) | 0.5766 (1) | 0.6323 (1) | 0.0942 (280) | 1.04949 | 374 |
| D1 | Input | I | 0.6924 (1) | 0.5616 (1) | 0.6126 (1) | 0.0798 (298) | 1.04213 | 392 |
| D1 | Input | S | 0.6402 (1) | 0.5479 (1) | 0.5756 (1) | 0.0646 (322) | 1.05726 | 362 |
| D1 | Input | H | 0.4990 (1) | 0.5464 (1) | 0.5305 (1) | -0.0474 (420) | 0.96796 | 388 |
| D1 | Item | Q | 0.6015 (1) | 0.5057 (1) | 0.4972 (1) | 0.0958 (268) | 1.03590 | 404 |
| D1 | Item | B | 0.6838 (1) | 0.4876 (1) | 0.5753 (1) | 0.1085 (228) | 1.07604 | 322 |
| D1 | Item | I | 0.6840 (1) | 0.5107 (1) | 0.5813 (1) | 0.1027 (250) | 1.07138 | 330 |
| D1 | Item | S | 0.6392 (1) | 0.5266 (1) | 0.5726 (1) | 0.0666 (330) | 1.07210 | 336 |
| D1 | Item | H | 0.4751 (1) | 0.5126 (1) | 0.5257 (1) | -0.0506 (420) | 0.97371 | 432 |
| A10 | Input | Q | 0.4179 (4) | 0.2074 (13) | 0.1653 (79) | 0.2105 (66) | 1.09495 | 180 |
| A10 | Input | B | 0.3954 (5) | 0.0751 (54) | 0.0405 (218) | 0.3203 (12) | 1.14731 | 84 |
| A10 | Input | I | 0.3434 (8) | 0.0717 (52) | 0.0169 (252) | 0.2718 (28) | 1.14063 | 96 |
| A10 | Input | S | 0.3533 (17) | 0.1219 (42) | 0.0486 (208) | 0.2314 (42) | 1.05800 | 312 |
| A10 | Input | H | 0.1281 (108) | 0.1362 (26) | 0.0918 (131) | -0.0081 (488) | 0.98074 | 436 |
| A10 | Item | Q | 0.3206 (15) | 0.1956 (10) | 0.1378 (104) | 0.1250 (172) | 1.06764 | 266 |
| A10 | Item | B | 0.2408 (40) | 0.0897 (39) | 0.0449 (218) | 0.1510 (144) | 1.03433 | 360 |
| A10 | Item | I | 0.2502 (37) | 0.1014 (32) | 0.0439 (223) | 0.1487 (148) | 1.02561 | 376 |
| A10 | Item | S | 0.3130 (21) | 0.1294 (38) | 0.0305 (222) | 0.1836 (96) | 1.03980 | 436 |
| A10 | Item | H | 0.1843 (79) | 0.1060 (46) | 0.0955 (139) | 0.0783 (296) | 1.00351 | 426 |
| DAYS | Input | Q | 0.6275 (10) | 0.6876 (2) | 0.6223 (11) | -0.0601 (338) | 0.93382 | 306 |
| DAYS | Input | B | 0.7614 (2) | 0.6555 (2) | 0.8146 (1) | -0.0533 (404) | 1.00406 | 500 |
| DAYS | Input | I | 0.7376 (4) | 0.6581 (2) | 0.8203 (1) | -0.0828 (314) | 1.00452 | 501 |
| DAYS | Input | S | 0.6350 (13) | 0.7778 (2) | 0.7766 (1) | -0.1429 (188) | 0.85924 | 254 |
| DAYS | Input | H | 0.4352 (56) | -0.1320 (369) | 0.3036 (177) | 0.1315 (206) | 1.05284 | 318 |
| DAYS | Item | Q | 0.6857 (3) | 0.6867 (2) | 0.5547 (25) | -0.0009 (476) | 1.03680 | 436 |
| DAYS | Item | B | 0.8788 (1) | 0.6553 (2) | 0.7376 (1) | 0.1412 (198) | 1.16941 | 226 |
| DAYS | Item | I | 0.8578 (1) | 0.6580 (2) | 0.7403 (1) | 0.1175 (234) | 1.15740 | 224 |
| DAYS | Item | S | 0.6772 (3) | 0.7747 (2) | 0.6482 (11) | -0.0974 (244) | 0.93778 | 370 |
| DAYS | Item | H | 0.4650 (43) | -0.1011 (364) | 0.3224 (164) | 0.1426 (198) | 1.08158 | 282 |
| MONTHS | Input | Q | 0.5852 (1) | 0.5861 (1) | 0.5502 (1) | -0.0010 (490) | 0.95270 | 320 |
| MONTHS | Input | B | 0.6592 (1) | 0.5876 (1) | 0.6071 (1) | 0.0522 (340) | 1.03293 | 456 |
| MONTHS | Input | I | 0.6590 (1) | 0.5716 (1) | 0.5861 (1) | 0.0730 (298) | 1.00677 | 478 |
| MONTHS | Input | S | 0.6669 (1) | 0.5607 (1) | 0.5799 (1) | 0.0870 (280) | 0.99301 | 460 |
| MONTHS | Input | H | -0.0142 (162) | -0.0945 (106) | -0.0704 (217) | 0.0562 (308) | 1.01171 | 430 |
| MONTHS | Item | Q | 0.5580 (1) | 0.5487 (1) | 0.5274 (1) | 0.0093 (452) | 0.93616 | 290 |
| MONTHS | Item | B | 0.5830 (1) | 0.5855 (1) | 0.5280 (1) | -0.0025 (500) | 0.94605 | 308 |
| MONTHS | Item | I | 0.5679 (1) | 0.5736 (1) | 0.5233 (1) | -0.0058 (490) | 0.93437 | 282 |
| MONTHS | Item | S | 0.6320 (1) | 0.5615 (1) | 0.4849 (1) | 0.0705 (316) | 0.97301 | 414 |
| MONTHS | Item | H | 0.1508 (27) | -0.0278 (39) | -0.0428 (173) | 0.1786 (100) | 1.02390 | 392 |

### Reconstructing a number

In the [JSON](w10a_results.json), `panels.InputD1.models.H.middle.value[2][0][2]` selects native, PC-score R², P3. Replace `value` by `upper` for its exact numerator. Use `middle_difference.two[2][0][2]` for the best-cycle contrast. `models.H.depth` labels per-call rows, including every native block. The model records contain upper-triangle distances, normalized PC scores, variance shares, stage deltas, trajectory contrasts and wrap ratios. Pair records include nine sampled native calls, all matched middle cells and weights under `middle_cells`. `cross_domain.ItemD1_A10.HQ` maps H digits to Q letters. `templates` contains normalized coordinates, residual checks and every permutation. All displayed statistics are rounded from these files. The receipt records byte parity.
