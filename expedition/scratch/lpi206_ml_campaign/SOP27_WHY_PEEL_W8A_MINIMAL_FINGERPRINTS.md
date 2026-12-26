# W8-A · Minimal-input fingerprints and attention–MLP opposition

LPI-210 · 20 December 2026 · [Data and full precision](w8a_results.json) · [Reproduction script](scripts/probe_w8a_minimal_input_fingerprints.py) · [Receipt](RECEIPT_W8A.md)

**The MLP increased global alignment and reduced local agreement on the same inputs.** With `Input: `, all seven cross-family pairs gained centered linear CKA after the MLP and all seven lost shared top-five neighbors. Mean changes were +0.003310 and −0.004406. Only three pairs gained CKA after top-16 removal. The raw CKA change averaged −0.000166 on bare inputs. A universal alignment role for negative feedback fails these swaps.

**The strongest reproducible structure was the framed integer ordering.** Across five checkpoints, middle-layer Euclidean distance correlated 0.804–0.846 with log-number distance. The interpretation remains limited by digit length and tokenization. The frame also changed which words received stronger opposition.

## Design and audit trail

The local scan covered the Hugging Face hub and hf-releases. Five causal checkpoints provide three model lineages. E5-small uses a BERT encoder with post-LayerNorm, Theta-200M encodes weights, Hone-X has zero attention, and the local Inkling Mini weights exceed the size cut. The Aletheia 0.5B specialists and compact Siliquant variants repeat existing lineages. The small HoloSphere releases use a different byte architecture and custom checkpoints. No additional standard causal family with this pre-RMSNorm intervention was identified. Qwen base and Instruct share a tokenizer and ancestry. The requested AdamW–Muon comparison is a lineage contrast. Hone also changes architecture, tokenizer, corpus and quantization. No optimizer was randomized or independently verified from training logs.

| Key | Decoder | Calls | Middle inclusive | Sample calls | Single target bare / framed |
|---|---|---|---|---|---|
| Q | Qwen2.5-0.5B | 24 | 4–19 | 0 3 6 9 12 15 18 21 23 | 20 / 33 |
| B | Qwen2.5-1.5B | 28 | 4–23 | 0 3 7 10 14 17 21 24 27 | 20 / 33 |
| I | Qwen2.5-1.5B-Instruct | 28 | 4–23 | 0 3 7 10 14 17 21 24 27 | 20 / 33 |
| S | SmolLM2-360M | 32 | 5–26 | 0 4 8 12 16 20 24 28 31 | 22 / 34 |
| H | Hone-0-v2-600Cell-Muon-125M | 12 | 2–9 | 0 1 3 4 6 7 9 10 11 | 17 / 27 |

Eight intervals give nine requested depths. Call index is min(L−1, floor(dL)) for d = 0, ⅛, …, 1. Each model drops floor(L/6) calls at either end for the middle mean, following [W6-B](REPORT_W6B_NEGATIVE_HOMEOSTASIS_ORIGIN.md). Each middle call spans an equal interval of [0,1] within that model. Each pair uses all intersections weighted by interval length, so neither stack skips calls. The seven cross-family pairs have equal weight. This gives Qwen three representatives and reuses models across pairs.

The 64 strings are in JSON order. No BOS, chat template, suffix or special token was added. Each target uses the last actual token. The framed target always starts after position zero. The counts above use token offsets overlapping X, including space-merged pieces. All paths, revisions, tokenizer hashes, pieces, IDs, offsets and counts are under `models.<key>`. The prefix tree shares deterministic causal computation. Hone adds input normalization and step modulation before each six-block traversal as applicable. Its final h precedes the memory mixer. FP32 captures are hashed in call × capture × (bare then framed) × width order. Geometry uses FP64. A separate native first-block check on 128 inputs per model gave maximum relative output L2 error below 3.71×10⁻⁷. This check covers the first block only.

Following [W2-C](REPORT_W2C_UNIVERSAL_CATHEDRAL_INTERP.md) and [portal 356](../../cartography/frontier_portals.md), these are observational Gram comparisons. The quotient warning in muat and the loop-pass distinction in Inky matter here. Shared distances do not identify shared coordinates or causal transport. The pretrain index supplies no corpus matching evidence.

## T1 · Surface and frame swap

| Frame | Raw h CKA | Mantel ρ | mKNN@5 | Partial ρ | Stricter ρ |
|---|---|---|---|---|---|
| bare | 0.266675 | 0.349665 | 0.592333 | 0.282109 | 0.095797 |
| framed | 0.920604 | 0.744299 | 0.621700 | 0.635169 | 0.286157 |

For each pair and layer, regress average ranks of upper-triangle cosine similarities on centered ranks of character 1–3-gram set Jaccard, normalized Levenshtein similarity, absolute length difference, length sum and absolute token-count differences for both models. Correlate the two residuals. SVD drops redundant columns. The stricter pooled check adds unordered group-pair indicators and each tokenizer's final-ID equality. The reduction to 0.286157 framed shows how much pooled agreement tracks broad classes and token endings. These partial correlations are descriptive. Their dyads share items.

The frame changes both position and segmentation. It leaves the sense of “bank” unspecified. The supplied labels are operational. “Square” and “triangle” can have other uses. The two noun lists differ in length and frequency matching was unverified. No causal effect of ambiguity can be read off these groups.

## T2 · Basis, outliers, metrics and null

| Frame | h variant | CKA | ρ | mKNN@5 | Partial ρ |
|---|---|---|---|---|---|
| bare | h | 0.266675 | 0.349665 | 0.592333 | 0.282109 |
| bare | h_centered | 0.266675 | 0.400103 | 0.577512 | 0.251845 |
| bare | h_tail4 | 0.561243 | 0.159645 | 0.378945 | 0.192304 |
| bare | h_tail16 | 0.508513 | 0.136220 | 0.204211 | 0.124129 |
| framed | h | 0.920604 | 0.744299 | 0.621700 | 0.635169 |
| framed | h_centered | 0.920604 | 0.885332 | 0.657998 | 0.737463 |
| framed | h_tail4 | 0.789903 | 0.437501 | 0.441228 | 0.441531 |
| framed | h_tail16 | 0.662969 | 0.240998 | 0.180080 | 0.223906 |

| Model | Bare top 4 / 16 energy | Framed top 4 / 16 energy |
|---|---|---|
| Q | 0.9998207 / 0.9999278 | 0.6998221 / 0.8638744 |
| B | 0.9997994 / 0.9999370 | 0.6735898 / 0.8423283 |
| I | 0.9998063 / 0.9999394 | 0.6773729 / 0.8445746 |
| S | 0.9999280 / 0.9999732 | 0.8185351 / 0.9209337 |
| H | 0.5237293 / 0.7685962 | 0.5046162 / 0.7290955 |

Energy is the mean fraction of uncentered squared singular values removed from h. Fit directions on all 64 items per model, mode, call and representation before subsetting. The [V5](EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V5.md) extreme concentration appears for bare Qwen and Smol. Framed top-16 shares range from 72.91% to 92.09%. Bare CKA rises after stripping while ρ and neighborhood overlap fall. All three decline on framed h. Centering improves framed cosine agreement without that loss of energy directions.

CKA is the Frobenius cosine of doubly centered linear Grams on the scored subset. Centered h first subtracts the 64-item mean. Mantel ρ uses unique off-diagonal cosine pairs and average ranks. mKNN averages the intersection fraction of each item's two directed cosine top-five lists, excluding self and breaking ties by item order. At n=6 every other item is selected, so the false-formula mKNN equals one under every permutation.

The null relabels the right model's stimuli within the scored set 200 times, applying the same permutation at every middle call and stage. PCG64 seed is 2100801 + subset size. One-sided p = (1 + count ≥ observed)/201 with 10⁻¹² tie tolerance. For every framed cross-family pair all four pooled h variants and three metrics reached 1/201. Bare raw h reached at most 2/201. For raw framed MLP changes, 5/7 CKA, 3/7 ρ and 3/7 mKNN comparisons pass nominal doubled-tail p < .05. These are unadjusted tests of stimulus correspondence. They do not test unseen checkpoints or isolate training effects. The null uses permuted stimuli, with no fresh-weight arm.

## T3 · Contrast flips

### What does the MLP change?

Triples give CKA / ρ / mKNN@5. The first table averages the seven cross-family pairs. Both tables use all middle calls and the full 64-item panel. Tail-16 fits x, x+a and h separately, so its increments include changes of projection.

| Frame | Basis | x | x+a | h | Δ attention | Δ MLP |
|---|---|---|---|---|---|---|
| bare | raw | 0.265572 / 0.349802 / 0.586513 | 0.266841 / 0.363399 / 0.593520 | 0.266675 / 0.349665 / 0.592333 | 0.001269 / 0.013597 / 0.007007 | -0.000166 / -0.013734 / -0.001187 |
| bare | tail16 | 0.506839 / 0.134113 / 0.206932 | 0.509987 / 0.136561 / 0.208526 | 0.508513 / 0.136220 / 0.204211 | 0.003148 / 0.002448 / 0.001594 | -0.001474 / -0.000341 / -0.004315 |
| framed | raw | 0.915599 / 0.738828 / 0.620053 | 0.917294 / 0.739098 / 0.626106 | 0.920604 / 0.744299 / 0.621700 | 0.001695 / 0.000270 / 0.006053 | 0.003310 / 0.005201 / -0.004406 |
| framed | tail16 | 0.662414 / 0.237700 / 0.178051 | 0.664416 / 0.238920 / 0.183234 | 0.662969 / 0.240998 / 0.180080 | 0.002003 / 0.001220 / 0.005183 | -0.001448 / 0.002078 / -0.003154 |

| Pair framed | Raw h | Δ attention | Δ MLP | Δ MLP tail16 | Write CKA a / m / (m−b) |
|---|---|---|---|---|---|
| QB | 0.961040 / 0.865797 / 0.729063 | 0.002691 / 0.003863 / 0.000000 | -0.002601 / -0.002777 / -0.003828 | 0.001765 / 0.002744 / -0.004453 | 0.90164 / 0.90679 / 0.86863 |
| QI | 0.961512 / 0.859704 / 0.726719 | 0.002999 / 0.004831 / -0.003281 | -0.002780 / -0.004596 / -0.000273 | 0.003157 / 0.004646 / -0.004766 | 0.90225 / 0.90421 / 0.86852 |
| BI | 0.998538 / 0.994185 / 0.928906 | -0.000027 / -0.000278 / -0.001875 | -0.000144 / -0.000557 / -0.003125 | 0.003105 / 0.005709 / 0.014844 | 0.99274 / 0.99353 / 0.99064 |
| QS | 0.956929 / 0.883206 / 0.720650 | 0.000378 / -0.000993 / -0.003391 | 0.001124 / 0.001893 / -0.001296 | -0.009077 / -0.014773 / -0.019229 | 0.83819 / 0.89090 / 0.82471 |
| QH | 0.896497 / 0.660135 / 0.559766 | 0.002956 / 0.005951 / 0.013086 | 0.003467 / 0.008128 / -0.009961 | -0.001897 / 0.003988 / -0.001758 | 0.72620 / 0.81537 / 0.76758 |
| BS | 0.949130 / 0.844367 / 0.705852 | 0.001391 / 0.000189 / 0.001861 | 0.000099 / -0.001430 / -0.004943 | 0.001243 / 0.006089 / 0.002088 | 0.82460 / 0.87442 / 0.81866 |
| BH | 0.908670 / 0.668171 / 0.551094 | 0.001765 / -0.004503 / 0.012500 | 0.005094 / 0.009083 / -0.007500 | -0.001492 / 0.002991 / 0.000937 | 0.73107 / 0.81395 / 0.77258 |
| IS | 0.947057 / 0.833503 / 0.702543 | 0.001393 / 0.001302 / 0.000170 | 0.000196 / -0.002354 / -0.002187 | 0.000980 / 0.006254 / -0.004631 | 0.82258 / 0.86952 / 0.81485 |
| IH | 0.909276 / 0.663445 / 0.553828 | 0.001695 / -0.003534 / 0.008203 | 0.005368 / 0.008752 / -0.001797 | -0.000701 / 0.003806 / 0.004453 | 0.72916 / 0.80323 / 0.77064 |
| SH | 0.876672 / 0.657268 / 0.558168 | 0.002286 / 0.003481 / 0.009943 | 0.007826 / 0.012333 / -0.003161 | 0.000811 / 0.006192 / -0.003942 | 0.73106 / 0.78572 / 0.75611 |

Mean framed cross-family write CKA is 0.771838 for a, 0.836158 for m and 0.789303 for m−b. Write overlap alone cannot determine the residual change because the sum also includes cross terms. Partial ρ fell after the MLP in six of seven cross-family pairs. The strongest raw CKA gain was SH. All three same-family pairs lost raw CKA. The base-to-Instruct comparison starts near saturation.

For the local intervention, let y=x+a, R(u)=√(mean(u²)+ε), F(u,s)=MLP(γ⊙u/s), b=F(x,R(x)), m=F(y,R(y)). Following [W7-A](REPORT_W7A_JACOBIAN_PEEL_AND_PAYOFF.md), g_frz = a·[F(y,R(x))−b]/‖a‖². Native gain replaces F(y,R(x)) by m. Smol uses ε=10⁻⁵ and the others 10⁻⁶.

Framed mean CKA(h) minus CKA(y+b) was +0.002640. Comparing h to h−g_frz a gave **−0.000067**. That second contrast removes the signed frozen response along a, retaining the radial difference. QS gave +0.001226 and QH −0.001298. Thus removing the whole fresh-input response and removing only this component yield different answers. Both edits are local to the observed call, with no propagation or behavioral test.

### Which items converge?

| Frame | Group | Raw h CKA / ρ / mKNN | Permutation mean | Partial ρ | Pairs p < .05 by metric |
|---|---|---|---|---|---|
| bare | integers | 0.346884 / 0.593960 / 0.639468 | 0.142323 / 0.002104 / 0.336053 | 0.445027 | 3 / 7 / 7 |
| bare | true_formulae | 0.919613 / 0.727697 / 0.811289 | 0.669581 / 0.025716 / 0.560330 | 0.661560 | 7 / 7 / 7 |
| bare | false_formulae | 0.928297 / 0.790409 / 1.000000 | 0.643224 / 0.009768 / 1.000000 | 0.492020 | 7 / 7 / 0 |
| bare | monosemous | 0.115723 / 0.322972 / 0.612477 | 0.127830 / -0.006528 / 0.257360 | 0.422367 | 0 / 7 / 7 |
| bare | polysemous | 0.587456 / 0.379797 / 0.623939 | 0.198464 / 0.007704 / 0.454537 | 0.228680 | 3 / 3 / 3 |
| framed | integers | 0.937005 / 0.845726 / 0.765414 | 0.634554 / -0.000524 / 0.334518 | 0.771567 | 7 / 7 / 7 |
| framed | true_formulae | 0.936953 / 0.787463 / 0.827549 | 0.667413 / 0.020503 / 0.560114 | 0.725271 | 7 / 7 / 7 |
| framed | false_formulae | 0.945274 / 0.776292 / 1.000000 | 0.645782 / 0.009870 / 1.000000 | 0.477450 | 7 / 7 / 0 |
| framed | monosemous | 0.919025 / 0.506396 / 0.688987 | 0.554236 / -0.007362 / 0.254768 | 0.421109 | 7 / 7 / 7 |
| framed | polysemous | 0.936259 / 0.264421 / 0.566707 | 0.904459 / -0.008349 / 0.452629 | 0.230255 | 6 / 3 / 4 |

Framed integers and monosemous words each beat polysemous words on ρ and mKNN in 7/7 cross-family pairs, and on CKA in only 3/7. The polysemous framed CKA null itself is 0.904459. Small panels have large CKA baselines and expected random neighbor overlap 5/(n−1). Bare monosemous ρ falls below bare polysemous ρ on average. Agreement among false answers can be high even without a truth signal.

| Framed h | Euclidean ρ abs / log | Cosine ρ abs / log | Cluster gap | Truth gap | Held-out margin |
|---|---|---|---|---|---|
| Q | 0.69327 / 0.80398 | -0.71208 / -0.81288 | 0.170063 | 0.035783 | 0.022647 |
| B | 0.77400 / 0.80620 | -0.78822 / -0.81198 | 0.161236 | 0.041822 | 0.025238 |
| I | 0.76313 / 0.81787 | -0.77457 / -0.82673 | 0.162629 | 0.041157 | 0.025438 |
| S | 0.79239 / 0.84589 | -0.80018 / -0.84391 | 0.113022 | 0.026107 | 0.017634 |
| H | 0.80935 / 0.83762 | -0.80504 / -0.84348 | 0.177844 | 0.064604 | 0.030081 |

Integer targets are absolute differences in n and log(1+n). Squared Euclidean distance preserves distance ranks. Cluster gap subtracts between-cluster mean cosine from within-cluster mean cosine for elements, shapes, calendar and geography. Truth gap is one minus the cosine between class means of unit vectors for 10 true and 6 false equations. For the margin, hold out each matched equation pair, build unit centroids on the other five pairs and average correct minus opposite centroid cosine across both held-out answers. All five margins are positive. The false answer is always the true value plus one. This design cannot distinguish truth from answer-token regularities. Across nine depths, mean cross-family correlations of probe trajectories in table order were 0.62143, 0.48810, 0.60952, 0.43810, 0.83571, 0.87619 and 0.89524.

### Does opposition follow ambiguity or shared neighborhoods?

Entries give mean cos(a,m) / frozen gain. The first two rows average checkpoints equally.

| Frame or model | integers | true_formulae | false_formulae | monosemous | polysemous |
|---|---|---|---|---|---|
| bare | -0.15710 / -0.15680 | -0.17193 / -0.29088 | -0.17570 / -0.29367 | -0.22950 / -0.38463 | -0.15039 / -0.16157 |
| framed | -0.22617 / -0.38949 | -0.14622 / -0.26872 | -0.15419 / -0.27643 | -0.23070 / -0.38131 | -0.24792 / -0.41032 |
| Q framed | -0.20165 / -0.42545 | -0.15408 / -0.35760 | -0.15995 / -0.36881 | -0.21521 / -0.45967 | -0.24940 / -0.50119 |
| B framed | -0.32808 / -0.59561 | -0.16782 / -0.36802 | -0.17928 / -0.37945 | -0.34521 / -0.56620 | -0.35846 / -0.59384 |
| I framed | -0.33734 / -0.60897 | -0.17795 / -0.38458 | -0.18864 / -0.39701 | -0.35320 / -0.58791 | -0.36339 / -0.61476 |
| S framed | -0.17744 / -0.28278 | -0.11236 / -0.18501 | -0.11830 / -0.18757 | -0.16888 / -0.25808 | -0.19277 / -0.30306 |
| H framed | -0.08635 / -0.03465 | -0.11892 / -0.04840 | -0.12476 / -0.04932 | -0.07097 / -0.03470 | -0.07555 / -0.03874 |

Every framed model had more negative mean cosine and frozen gain on polysemous than monosemous words. The bare model average reverses both signs of the contrast. Framed false formulae elicited slightly stronger opposition than true formulae on both measures in all five models. The framed all-item mean frozen gain ranged from −0.548544 (I) to −0.038956 (H).

For each stimulus average its shared-neighbor fraction over the seven pairs and middle calls. Correlate these 64 scores with each negative opposition statistic averaged across the five models and their middle calls. For raw h, Spearman ρ with −cos and −g_frz was +0.010577 / −0.018498 bare and −0.178892 / −0.217353 framed. Framed tail-16 values were −0.570375 / −0.526923. Group differences can drive these pooled associations. Pair-specific vectors and correlations are in `bridge`.

## T4 · Certificates and boundaries

| Finding | Verdict | Witness |
|---|---|---|
| CKA translation invariance | CERTIFIED_BEDROCK | With subset centering matrix J, J(X−1μᵀ)=JX because J1=0. Thus double-centered linear Grams coincide for any common translation. |
| Six-item neighbor saturation | CERTIFIED_BEDROCK | The unique size-five subset excluding self is the entire complement. Every permutation yields overlap 1. |
| A universal MLP alignment increase | FALSE_BEDROCK_SUSPECT | Framed QS raw ΔCKA +0.0011243631154989916, ΔmKNN −0.001296164772727274, tail ΔCKA −0.009076905391917833. BI raw ΔCKA −0.00014378703578470377. |
| Stripping uncovers a universal semantic tail | FALSE_BEDROCK_SUSPECT | Bare pooled cross-family ρ falls from 0.349665 to 0.136220. Framed CKA falls from 0.920604 to 0.662969. |
| Ambiguity determines opposition or convergence | FALSE_BEDROCK_SUSPECT | Mean monosemous vs polysemous frozen gain is −0.384625 vs −0.161572 bare and −0.381312 vs −0.410319 framed. |
| Number line, noun structure and truth | OPEN_BOUNDARY | Positive framed distance correlations, cluster gaps and held-out margins coexist with string, category and answer confounds. |
| Opposition causes shared geometry or follows from optimizer choice | OPEN_BOUNDARY | Projection contrasts reverse between QS and QH. SH gains 0.007825573261889427 raw CKA while losing 0.003160511363636361 mKNN. No optimizer intervention. |

The [W4-A sieve](SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md) reserves certification for deductions. The empirical signs apply to this battery only.

## Numeric provenance

Tables round for display. Read `schema` for array orders. For example `framed.pairs.QS.all.middle_deltas[1][0]` is the raw MLP CKA increment. `middle_cells` gives both call indices and weights for `all.cells` and `all.cell_deltas`. Subsets retain the nine samples and full weighted means. Per-call probes, energy, category means and 64 individual opposition triples are under each mode's `models`. Per-pair `permutation` gives null mean, population SD, exceedances and p for h variants and the first four deltas. The JSON stores full-precision results and capture digests, with activations regenerated from pinned local weights.
