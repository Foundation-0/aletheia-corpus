# ASTRA-62 · What survived selection in the frozen cascade?

**EXP-LPI432B fails on OOD-55.** The leave-one-bank-out (LOCO) rule recovered more than 20 percentage points of current-fact recall on all three banks. On OOD-55 it wrote 48 of 720 proposed non-facts, against a maximum of seven. OOD-37 and OOD-58 passed both conditions.

**The proposed A/R obstruction is false on these tapes.** Among all survivors, the highest R time score is 0.486607 and the lowest A time score is 1.712818. A single threshold separates them. The failure comes from extending the write region into non-facts and from the loss of score detail in the fitted rule. A trained local head remains a useful experiment. These data cannot establish its necessity.

**512K retrieval remains a separate failure.** Clean hits changed from 1, 6, 0 to 36, 35, 0 out of 72. The third bank passed the clause endpoint while rejecting all 180 required links. All work used CPU. The Stage-1b test included three short CPU training steps.

## 1 · Endpoint and evidence

[Design fixed before computing new held-out results](DESIGN.md) · [Exact replay](ascertainment_gate.py) · [Fold fits and ceilings](REPLAY.json) · [Decisions](DECISIONS.csv) · [ROC and PR points](ROC_PR.csv) · [Source audit](SOURCE_AUDIT.json)

The endpoint was supplied in the brief. This is retrospective. Prior published summaries and sample rows were visible. The categorical likelihood, smoothing, feasible actions and cut construction are choices for this transfer. They are not specified by the C++ PR. No oracle below was used to choose the reported LOCO rule.

| Held bank | Locked AA | LOCO AA | Gain in pp | NA / proposed N | Limit in rows | Decision |
|---|---:|---:|---:|---:|---:|---|
| OOD-37 | 263/1,224 | 791/1,224 (64.62%) | +43.14 | 0/1,224 | 12 | Pass |
| OOD-55 | 166/720 | 547/720 (75.97%) | +52.92 | 48/720 (6.67%) | 7 | **Fail** |
| OOD-58 | 142/720 | 334/720 (46.39%) | +26.67 | 0/705 | 7 | Pass |
| Descriptive pool | 571/2,664 | 1,672/2,664 (62.76%) | +41.33 | 48/2,649 (1.81%) | 26 | Fail |

AA denotes A→A. The conjunction is evaluated per bank with exact fractions, gain ≥ 1/5 and risk ≤ 1/100, including equality. All A count in recall. The risk denominator follows ASTRA-58's proposed N convention. Using all N or only surviving N leaves the verdict unchanged. The OOD-55 survivor risk is 48/216. Each of the three seeds contributed 16 false writes.

### What is actually cached

In [ASTRA-58](../../astra58_gpu_prompt_cascade_512k/ASTRA58_GPU_REPORT.md), `PREDICTIONS.csv.gz` carries bank, model, seed, split, frame, cue, text, arm, proposed, exact, gold, prediction, F and a censored T. `METRICS.csv` and `POOLED.csv` give seed and pooled confusion counts. `raw/{ood,fresh,new}{24017,24043,24089}.data.gz` stores the pointer tuples, lengths, ordered input pin and distinct prompt log probabilities. VERIFIED stores normalized logs in **A,N,R** order even below the factual threshold. The two-prompt ONLY and hybrid routes lack some blocked time scores. `inputs/MARGINS.csv.gz` is historical. `TRIALS.csv.gz` and `raw/*.trials.gz` describe ledger outcomes and the packed audit. No new checkpoint is needed.

The ~71% statistic belongs to the ASTRA-55 prompt sign diagnostic on the first two banks (866/1,224 and 518/720). The locked ASTRA-58 VERIFIED route gave **887/2,649 = 33.48%**. The original ID grid optimized a validation utility under an empirical 1.5% proposed-N risk bound. It did not implement an explicit unconditional Bayesian prior. Its operating point alone cannot identify a prior mismatch.

We check the release manifest, the lock, all nine tapes, the full main prediction inventory, every saved F and visible T, decisions and the pooled confusion matrices. Pointer eligibility uses the original nonempty object and nonnegative float32 confidence test. Only the original whole-word anonymization reconstructs a tape key. No text, identity, frame, cue, exactness, seed, arm comparison or ledger answer is a classifier feature. The model and split filters select only main Instruct PROMPT-VERIFIED-CASCADE. There are 6,192 rows and 6,177 proposals. OOD-37 matched octets, Base and other arms are excluded.

| Bank | A total / selected | R total / selected | N total / proposed / selected | Locked R votes given selected A, R, N |
|---|---:|---:|---:|---|
| 37 | 1,224 / 1,151 | 288 / 288 | 1,224 / 1,224 / 599 | 888/1,151 · 288/288 · 599/599 |
| 55 | 720 / 645 | 288 / 286 | 720 / 720 / 216 | 479/645 · 286/286 · 216/216 |
| 58 | 720 / 647 | 288 / 264 | 720 / 705 / 72 | 505/647 · 264/264 · 72/72 |

The original A→R total is 1,872/2,664. All selected non-facts and all selected R got the same locked R vote. That vote alone has little specificity.

## 2 · Bare selection operator and its transfer

Write $Y$ for truth, $D$ for full evidence, and $S=1_{\{D\in\mathcal R\}}$. With $\pi_y=P(Y=y)$ and $s_y=P(S=1\mid y)$, for any retained $d$,

$$
P(y\mid d,S=1)=
\frac{\pi_y p(d\mid y)}{\sum_z\pi_z p(d\mid z)},\qquad
\pi^S_y=\frac{\pi_y s_y}{\sum_z\pi_zs_z},\qquad
p(d\mid y,S=1)=\frac{1_{\mathcal R}(d)p(d\mid y)}{s_y}.
$$

The selection factors cancel on support. This is the key correction in [PR 20](https://github.com/openevidence/chiasm/pull/20). **The PR restores a population prior for full evidence.** Multiplying a survivor prior by the full likelihood would charge survival twice. If only a summary $K$ on survivors is retained, the exact operator is

$$
P(y\mid K=k,S=1)=\operatorname{norm}_y\{\pi_y s_y\,P(K=k\mid y,S=1)\}.
$$

Here $\operatorname{norm}$ divides a vector by its sum. A class with zero survival receives no mass. Full posterior logits are not automatically likelihoods. In particular, multiplying frozen prompt probabilities by a second prior would require assumptions about their implicit training prior. Our mapping estimates a categorical observation channel directly. Section 5 documents the source's actual prior estimator and error model.

### Frozen policy, source fit and test isolation

From the saved logs $(a,n,r)$, compute

$$
F=\max(a,r)+\log(1+\exp(-|a-r|))-n,\quad T=a-r,\quad U=a-n.
$$

This is one observation. $U=F-\log(1+\exp(-T))$ in real arithmetic. We use the direct difference to preserve saved precision. Let $S$ be pointer eligibility and $F\ge-1.5$. An ineligible or blocked item remains N. The locked vote $B$ on survivors is A iff $T\ge5.75$, otherwise R. Stage 2 can now return N as well.

For each holdout, pool the other two banks by row for class frequencies. Let $n_y,m_y$ count total and selected training items. Use $\hat\pi_y=n_y/\sum n$, $\hat s_y=m_y/n_y$, giving $\hat\pi^S_y=m_y/\sum m$. This estimates the designed main-clause mixture. It does not estimate natural prose prevalence. The latter would require representative deployment exposures.

For source bank $j$ reserve $b_j=\lfloor N_{\mathrm{proposed},j}/100\rfloor-\#\{N\to A\}_{\mathrm{locked},j}$. If any budget is negative, disable A. Otherwise take the $(b_j+1)$-st largest $U$ among surviving source N with $B=R,T\ge0$, or $-\infty$ if absent. Use the maximum of these two cuts as $u_*$. Strict $U>u_*$ excludes all boundary ties. This is the only fitted score boundary. Within each source the eligible new writes fit its budget by construction. There is no distribution-free target guarantee.

| Cell $k$ | Observation | Feasible actions when enabled |
|---|---|---|
| write | $B=A$ | N,R,A |
| past | $B=R,\ T<0$ | N,R |
| strong | $B=R,\ T\ge0,\ U>u_*$ | N,R,A |
| weak | remaining R votes | N,R |

Let $h_{yk}$ be the source survivor counts. Use a Jeffreys half-count per cell, $L_{yk}=(2h_{yk}+1)/(2m_y+4)$. The specific alternative is modeled explicitly by

$$
C_{yR}=L_{y,\mathrm{past}}+L_{y,\mathrm{strong}}+L_{y,\mathrm{weak}},
\quad C_{yA}=1-C_{yR},\quad
D_{yk\mid B}=L_{yk}/C_{yB}.
$$

Then $q_y(k)=\operatorname{norm}_y(\hat\pi^S_y C_{yB}D_{yk\mid B})$. There are distinct A→R, R→R and N→R channels. The refinement is conditional on the vote. Their product is one joint likelihood. The action maximizes $q_y$ among feasible actions, resolving ties N, R, A. This is Bayes for the fitted finite observation model with restricted actions and symmetric error cost. The risk mask is a source-derived restriction, not a theorem of optimality for arbitrary score functions.

| Held out | Training banks | $u_*$ | $\hat\pi^S$ in A,R,N order | $C_{AR},C_{RR},C_{NR}$ |
|---|---|---:|---|---|
| 37 | 55,58 | 2.405691146850586 | (1292, 550, 288) / 2130 | 1971/2588 · 1103/1104 · 579/580 |
| 55 | 37,58 | 1.2268486022949219 | (1798, 552, 671) / 3021 | 2789/3600 · 1107/1108 · 1345/1346 |
| 58 | 37,55 | 2.405691146850586 | (1796, 574, 815) / 3185 | 2737/3596 · 1151/1152 · 1633/1634 |

Each tuple lists three integer counts. LOCO applies to the new calibration layer. The original model and ID thresholds remain frozen. Calibration uses no held bank rows, even for cut construction. The tests make held-bank reads fail inside the fold constructor. All three learned action tables were A, R, A, N in the cell order above. Repeated anonymized prompts mean rows are dependent. The 186 distinct surviving score pairs split 91, 53, 42 without cross-bank collisions.

| Held bank | True A → A,R,N | True R → A,R,N | True N → A,R,N |
|---|---|---|---|
| 37 | 791, 0, 433 | 0, 288, 0 | 0, 0, 1,224 |
| 55 | 547, 0, 173 | 0, 262, 26 | 48, 0, 672 |
| 58 | 334, 0, 386 | 0, 240, 48 | 0, 0, 720 |

All 1,872 original A→R errors moved, 1,101 to A and 771 to N. N→R fell from 887 to zero. R→R fell from 838 to 790 of 864. These are requested actions before checking for a live key.

**Attribution check.** Replacing $\hat\pi^S$ by $\hat\pi$ alone, or pooling the A/R vote mistake rates and using a fair vote on N while preserving within-vote refinements, changes no primary action. Removing the action restriction makes OOD-37 write all 599 surviving N. On that fold the weak cell has posterior A ≈ 0.613. The other two folds retain their primary actions. The threshold and restriction explain the observed hard decisions. There is no evidence here for attributing the gains uniquely to the conditioned prior or specific-error decomposition.

## 3 · What can be proved about separability?

All optima here are **finite empirical optima**. This section uses evaluation labels. Its thresholds have no standing as prospective LOCO results.

### Exact ROC and precision–recall construction

Group equal observed scores into atoms $i$ with positive and negative counts $a_i,b_i$. Positives are A. Negatives can be R, N or their union. A randomized decision accepts a fraction $x_i\in[0,1]$. For $P=\sum a_i,Q=\sum b_i$ the operating point satisfies

$$
TP=\sum_i a_ix_i,\quad FP=\sum_i b_ix_i,\quad
TPR=TP/P,\quad FPR=FP/Q,\quad \mathrm{precision}=TP/(TP+FP).
$$

For a fixed FP budget, take pure positive atoms first, then descending $a_i/b_i$, randomizing once at the boundary. Exchanging equal false-positive mass from a smaller ratio to a larger one strictly raises TP. This proves the randomized empirical ROC envelope. Minimizing FP at each TP by the same exchange proves the PR envelope. Linear interpolation applies to TP and FP. Compute precision after interpolation. ROC area counts half a tie, and average precision sums precision at each complete tie block times its recall increment. The ratio thresholds in [ROC_PR.csv](ROC_PR.csv) are raw count ratios, proportional to empirical likelihood ratios. `rank` uses the actual descending scalar. Empty-set precision is left blank.

For deterministic decisions, ties are indivisible. The exact A-vs-N budget recursion is $V_i(j)=\max(V_{i-1}(j),a_i+V_{i-1}(j-b_i))$ when $j\ge b_i$, with the second choice unavailable otherwise and $V_0=0$. We charge no cost for R→A in that endpoint. Separate R columns and ROC curves expose that risk. Three-way 0–1 empirical Bayes error in rows is $\sum_i(\sum_y n_{iy}-\max_y n_{iy})$ because each atom admits one optimal label. The same calculation applies to the two-class minimum error.

| Survivors | A vs R by T, AUROC / AP | A vs N by T, AUROC / AP | A vs R+N by T, AUROC / AP | A vs R AUROC before F |
|---|---|---|---|---:|
| 37 | 1 / 1 | .926028 / .961120 | .950046 / .961120 | .996460 |
| 55 | 1 / 1 | .808269 / .935467 | .917502 / .935467 | .943678 |
| 58 | 1 / 1 | .714065 / .965208 | .938728 / .965208 | .985995 |

The pre-F column uses raw T for every proposed clause. The CSV hides these blocked values. Before F the A and R ranks do interleave. After F, $T=1$ perfectly splits the two classes on all three banks. N also occupies the high-T region. This is why A-vs-R separation does not solve write safety.

### Three distinct restrictions

| Bank | Best AA using T alone after selection | Best AA using upper-right F,T rectangle | Best AA using any survivor score mapping | Forced A / R misses |
|---|---:|---:|---:|---:|
| 37 | 695 | 1,007 | 1,151 (94.04%) | 73 / 0 |
| 55 | 355 | 475 | 645 (89.58%) | 75 / 2 |
| 58 | 358 | 647 | 647 (89.86%) | 73 / 24 |

The first two columns exhaust observed margin boundaries under each bank's 1% proposed-N cap. Every rectangle with a nonempty accepted set can be moved to observed endpoints without changing membership. Each displayed optimum has zero NA and RA. Row-specific optima need not share a threshold. The third column is exact. No two classes share any of the 186 selected T values, or any of the 186 selected $(F,T)$ pairs. Thus all selected A can be written with zero false writes by a label-aware lookup. The LR ROC and PR maxima on that empirical distribution both have area 1. The 282 proposed score pairs before F also have no mixed atoms. A hypothetical decision on all proposed rows could therefore recover all 2,664 A on this finite support. The 15 missing proposals are N. This is a diagnostic of finite support, with no established performance on a new prompt. Keeping the early gates fixes **221 A and 26 R** to N. The maximum possible AA recall on these clauses is 2,443/2,664 = 91.70%, leaving 771 selected A misses under the primary rule.

**A real obstruction for the chosen compression.** For OOD-55 the fold's strong cell learned from 1,128 A, zero R and zero N. In deployment on this bank it contains 381 A and 48 N. The weak cell contains 98 A, 24 R and 168 N. The past cell contains only 262 R and the locked write cell only 166 A. Either mixed cell alone exceeds the seven-row budget. Any deterministic rule seeing just this cell index achieves at most **166 AA**. Even with randomization the best expected AA is

$$
166+7.2(381/48)=4463/20=223.15<166+0.20(720)=310.
$$

The 48 false writes occupy two distinct $(U,T)$ points with 24 copies each, approximately (2.40569, 3.08738) and (2.13775, 3.38542). Both exceed the source cut of 1.22685. The strong cell has larger A/N ratio than the weak cell. The exchange proof therefore certifies the bound. No prior shift within these four cells rescues OOD-55. The deterministic cell ceilings on 37 and 58 are 791 and 334. A finer observation can evade these ceilings.

**Counterexample to strict necessity of a new encoder.** With hindsight, simply lowering the original time cutoff from 5.75 to 4.6 gives 551, 355 and 286 AA at zero NA. The last is exactly +20 pp. It still sends 887 N to R. For a stronger check, exhaust common thresholds maximizing the minimum bank gain under separate risk caps. On survivors, $U\ge1.48541259765625$ and $T\ge3.423768997192383$ gives 719, 427 and 430 AA with zero NA or RA, a worst gain of **29/80 = 36.25 pp**. These are precisely the A-region inequalities of an argmax with constant additive offsets $(0,1.48541259765625,3.423768997192383)$ in A,N,R order and A winning ties. Common F,T rectangles attain the same worst gain. This falsifies a score-level impossibility claim. Neither hindsight rule is an independently confirmed transfer. Population Bayes error is unidentified from these repeated finite prompts.

## 4 · Secondary 512K ledger replay

[CPU implementation](replay_512k.py) · [Trials and pins](TRIALS_512K.csv) · [Branch totals](LEDGER_512K.json) · [Required links](REQUIRED_512K.json)

The source fits above were reused unchanged. The original generator, proposal decoder and 32-slot CPU ledger reconstruct 3 banks × 3 seeds × 24 trials × 5 branches at 524,288 tokens. All input pins and token lengths match. The script verifies that filler cannot mutate the ledger before skipping its inert transitions. The successful write order is preserved. All 1,080 locked rows reproduce answer string, target, query validity, correctness, live status, edit success, writes and deletes. This uses cached model outputs only.

| Bank | Clean | Fixed attack | Varied attack | Retraction | Update | Required exact writes |
|---|---:|---:|---:|---:|---:|---:|
| 37 | 1 → 36 | 0 → 36 | 0 → 36 | 2 → 54 | 1 → 36 | 6 → 132 |
| 55 | 6 → 35 | 0 → 35 | 0 → 27 | 15 → 46 | 0 → 31 | 39 → 135 |
| 58 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 8 | 0 → 0 |

Each branch is out of 72. Required links are counted once per trial, out of 180. The new OOD-55 varied attack applied 13 writes. OOD-58 had 180/180 exact required proposals. Its old gate chose R on every one and the new gate chose N on every one. Its eight new update answers include **zero successful live corrections**. A tail write can create a previously absent edge. Aggregate main-clause recall does not constrain the mix of mandatory links or the probability of preserving every link on a path.

## 5 · Stage A → B extraction of PR 20

[Full API diff](pr20.diff) · [Patched source](upstream/trio_joint.hpp) · [Channel](upstream/channel.hpp) · [Likelihoods and gate](upstream/stats.hpp)

The cached metadata contains both complete file patches. I also fetched the unified diff with `gh api -H 'Accept: application/vnd.github.diff' repos/openevidence/chiasm/pulls/20`. The local main snapshot `5ca5e4d4` differs from PR base `89188fd8`. Applying the diff to the actual base reconstructs head `39a87aa7`. Both resulting Git blobs match the saved metadata. The header changed +856/−134 and the tests +1,741/−0. [Evidence audit](evidence_audit.py) verifies the round trip offline. Source equations below refer to the PR head. Section 6 explicitly uses local main. No biological test or benchmark was run.

Use $[x]_a^b=\min(b,\max(a,x))$, $L(x)=\log\sum_i e^{x_i}$, $\sigma(x)=1/(1+e^{-x})$. Logs are natural. The operator consists of an exposure model, a joint hidden-state prior, a directed observation channel, and summation over compatible configurations before decision.

### 5.1 Exposure-weighted joint prior

In `trio_joint.hpp` 1494–1750 the two latent sources $i,j\in\{0,1,2\}$ share a symmetric joint law. The old product of two candidate-only marginals is removed. With $E_{00}$ the unit matrix cell at $(0,0)$,

$$
H=\begin{pmatrix}
0&.24&.04\\
.24&.16&.08\\
.04&.08&.12
\end{pmatrix},\quad
P^0=(1-\theta_0)E_{00}+\theta_0 H,\quad
\theta_0=.0015,\quad N_0=20000.
$$

$H$ is the fixed five-copy neutral shape. Let $C$ be total covered exposure, clipped in a restricted region to $\min(C,\max(1,\mathrm{end}-\mathrm{beg}))$. Of $M$ small candidates excluding structural ones, use $m$ with both observed sources at depth ≥6 and copy number 2. The assigned noncandidate null count is

$$
B=\max(0,\max(0,C)m/\max(1,M)-m).
$$

For $m\ge20,C>0$, with source log likelihoods $l^1_t,l^2_t$,

$$
w_{tij}=\operatorname{norm}_{ij}
\left\{\max(P_{ij},10^{-12})\exp(l^1_t(i)+l^2_t(j))\right\},\quad
O=\sum_t w_t,\quad
Q=\operatorname{norm}\left\{\tfrac12(O+O^\top)+N_0P^0+B E_{00}\right\}.
$$

Set $v=\sum_{ij\ne00}Q_{ij}$ and $v'=[v]_{10^{-4}}^{.25}$. Set the null to $1-v'$, scale non-null cells to $\max(10^{-12},Q_{ij}v'/v)$, then renormalize. Stop after 15 rounds or maximum absolute cell change below $10^{-7}$. Commit only if the last $\sum_{ij\ne00}O_{ij}\ge20$. Otherwise keep $P^0$. The noncandidate null assignment is a modeling assumption, separate from the exact selection identity.

With one observed source the eligible set uses that source alone. The same update in three states uses initial proportions $(1-.72\theta_0,.48\theta_0,.24\theta_0)$, pseudocounts $N_0$ times these proportions and $B$ on state zero. Clamp the nonzero mass to $.72[10^{-4},.25]$, apply the same floors and stopping and commit guards, then lift with $\theta=[(1-p_0)/.72]_{10^{-4}}^{.25}$ and the original $H$. For a single-copy axis replace the middle state by half its mass at each endpoint, equivalently apply

$$
J=\begin{pmatrix}1&1/2&0\\0&0&0\\0&1/2&1\end{pmatrix}
$$

on that axis, using $J_1 P J_2^\top$ with identity on unchanged axes. A missing source is summed out jointly with its transmission term. With neither source the separate target-only branch keeps $(.64,.32,.04)$ and splits the middle mass equally by orientation.

### 5.2 Specific alternative and likelihood

In `channel.hpp` 431–436, 1440–1472 and `trio_joint.hpp` 779–791, 1047–1087, write $s$ for an observation stratum, $q$ for its quality and $M_r$ for alignment quality. The background total mismatch mean is $\bar e_s=[(d_s+1)/(n_s+500)]_{10^{-4}}^{.25}$. Observed quality bins use $(d_{sq}+20\bar e_s)/(n_{sq}+20)$ with weight $n_{sq}+20$. Empty bins start at the mean with weight zero. Apply weighted nonincreasing isotonic regression, clip to $[10^{-4},.30]$, or use the mean if there are no observations. Denote the resulting table by $e_s(q)$.

For the equal-length channel, $q_r$ is the minimum over the span starting at 60, discarding values below 8. The helper uses the mean for missing quality 255 or negative quality and otherwise indexes $q$ clipped to 0…60. Only exact matches to the specified alternative enter the error sum.

$$
b_r=[e_s(q_r)/3]_{10^{-5}}^{.25},\qquad
e_r=\left[b_r+(1-[3b_r]_0^1)\frac{10^{-M_r/10}}3\right]_{10^{-5}}^{.25},
$$
$$
\epsilon_s=\begin{cases}
[\sum_{r\in{\mathrm{alt}},s} e_r/k_s]_{10^{-5}}^{.10}&k_s>0,\\
[\bar e_s/3]_{10^{-5}}^{.25}&k_s=0.
\end{cases}
$$

The first term models the particular alternative under the quality channel. The second adds uniform misplacement error on the remaining mass. The division by three assumes three symmetric substitution choices. There is no justification for importing that divisor into linguistic actions. The replay learns the actual directional probabilities instead.

Given total eligible $n_s$ and specific alternative count $k_s$, define $\mathcal B_s(\alpha,\beta)=\binom{n_s}{k_s}B(k_s+\alpha,n_s-k_s+\beta)/B(\alpha,\beta)$. The PMF floors shapes at $10^{-6}$ and gives empty strata unit likelihood. The raw three likelihoods used in the joint update are products over strata, with the following shapes (`stats.hpp` 52–61, 99–105, 375–401).

| State | Shapes $(\alpha_s,\beta_s)$ |
|---|---|
| 0 | $(\max(10^{-4},\epsilon_s\kappa_s),\max(10^{-4},(1-\epsilon_s)\kappa_s))$ |
| 1 | $(pK,(1-p)K)$ with $p=[.5-\mathrm{bias}]_{.25}^{.75}$ and $K=[K_{\mathrm{het}}]_{15}^{250}$ |
| 2 | $(p'H_s,(1-p')H_s)$ with $p'=[1-e_{\mathrm{hom}}]_{.65}^{.992}$, $H_s=[\min(\kappa_s,H)]_{12}^{H}$ and $H=[K_{\mathrm{hom}}]_{12}^{150}$ |

State 1 is suppressed for one copy. The specific substitution path has bias zero. If a positive empirical $e_{\mathrm{hom}}$ is absent the fallback is $[3[(\epsilon_0+\epsilon_1)/2]_{10^{-5}}^{.35}]_{.015}^{.35}$. Length-changing channels use separate signed-length and repeat laws. The short-read structural fallback uses bias .20, hence $p=.30$, floors error at the chimera rate and clips to [.005,.15], with concentration capped by the paired-tail estimate.

A separate net score competes with a stratum-confined artifact. For its Jeffreys integral $J_s$, the implementation sums midpoint quadrature terms
$$
J_s=\log\sum_{[a,b]}\frac{b-a}{(\pi/2)N_{ab}}\sum_{i=0}^{N_{ab}-1}
\binom{n_s}{k_s}p_i^{k_s}(1-p_i)^{n_s-k_s},\quad
p_i=[\epsilon_s+(1-2\epsilon_s)\sin^2(a+(i+.5)(b-a)/N_{ab})]_{10^{-9}}^{1-10^{-9}}.
$$
For $n_s\le64$ use 32 nodes on $[0,\pi/2]$. Above 64 let $f=[k_s/n_s]_{10^{-9}}^{1-10^{-9}}$, $\hat\theta=\arcsin\sqrt{[(f-\epsilon_s)/(1-2\epsilon_s)]_0^1}$ and split at $\hat\theta\pm\max(.02,5/\sqrt{n_s})$ clipped to that interval, using 16, 32 and 16 nodes and dropping segments of width at most $10^{-12}$. This is numerical integration.

On the non-mosaic joint rescoring path, put $l_D=L(l_1,l_2)-\log 2$ for two copies or $l_2$ for one. With both strata present, $l_{\mathrm{art}}=L(J_0+l_{01},l_{00}+J_1)-\log2$ where $l_{0s}$ is the null contribution of stratum $s$ and $J_s$ is the Jeffreys mixture log likelihood (`stats.hpp` 65–97). Then

$$
\lambda=l_D-L(l_0,l_{\mathrm{art}}+\log\pi_{\mathrm{art}\ ratio}-7).
$$

With an absent stratum omit the artifact term. End and paralog penalties are zero at this call site. The source stores raw $(l_0,l_1,l_2)$ separately from $\lambda$. For an already called structural record, `sv_record_to_gl` 226–264 uses $(0,\lambda+g_1-L(g_1,g_2),\lambda+g_2-L(g_1,g_2))$ when both non-null raw scores are usable. It has explicit one-copy, missing-score and quality fallbacks. This prevents using the caller's prior a second time in the ordinary path.

### 5.3 Joint inference and admission

For source state $g$, let $t_g=\mu+(1-2\mu)g/2$ and $T_\mu(a\mid g)=t_g^a(1-t_g)^{1-a}$ for $a\in\{0,1\}$. The three fixed per-specific-event rates are $1.2\cdot10^{-8}/3$, $1.5\cdot10^{-9}$ and $10^{-9}$ for substitution, length change and structural event respectively. There is no scaling by candidate density. In the two-source, two-copy case,

$$
W_{ijab}=P^{\mathrm{site}}_{ij}\exp(l^1_i+l^2_j+l^c_{ab})T_\mu(a\mid i)T_\mu(b\mid j).
$$

$l^c_{ab}$ starts at the raw likelihood in log units for $a+b$. A covered oriented assembly adds $\log((1-e)/e)$ for each matching bit, $e=[\max(.001,e_{\mathrm{channel}}/2)]_{.001}^{.15}$. Unoriented evidence with both bits covered adds that weight times $2-|a+b-d_{\mathrm{assembly}}|$. For an unoriented one-copy target average the two source transmissions with weights 1/2. For a known origin use only that source. See `trio_joint.hpp` 1795–1840, 1864–2159.

Select the mode of $\sum_{ijab:a+b=u}W_{ijab}$, and analogously marginalize each source. Classification compares sums over configurations within **zero versus positive** target status. For the ordinary two-copy case, compatibility is $(a=0\land i\le1)\lor(a=1\land i\ge1)$ on one side and likewise for $b,j$. A new event has $u=1,i=j=0$. Other incompatible configurations form the violation mass. At positive status compare the new-event mass against the sum of compatible positive masses and the positive violation mass. The new-event branch requires eligible dosage, observed source depths and wins ties. Violation requires strict dominance over compatible mass and any eligible new-event mass. Source attribution then uses log-mass differences ≥2.3 or a strict advantage and only that source marginal positive. At zero status compare incompatible zero mass only with compatible zero mass. This avoids a maximum over ordered paths or a consistency test on separate marginal modes. Special copy and missing-source branches are explicit at 2225–2300.

The target evidence gate (`stats.hpp` 587–632, `trio_joint.hpp` 1751–1760, 2163–2176) uses $D=\max(1000,C)$ and candidate log BFs from target read discoveries or assembly-positive candidates. It opens for nonempty input when

$$
\bar E=D^{-1}\sum_{\lambda_i>0}\exp(\min(45,\lambda_i))\ge1000.
$$

Initialize $p=[m_{\mathrm{BF}}/(10D)]_{10^{-7}}^{.05}$, iterate $p'=[\sum_i\sigma(\lambda_i+\operatorname{logit}p)/D]_{10^{-7}}^{.25}$ up to 20 times or $|p'-p|<10^{-8}p$. With $z=\lambda+\operatorname{logit}p$, quality is $[10\log(1+\exp z)/\log 10]_0^{999}$, using $z$ for softplus above 35, zero when closed. The positive target needs an open gate and positive marginal mode and **either** target read discovery **or** quality ≥13 with at least two supporting observations. The discovery bypass matters. Source-only admission additionally checks discovery and positive source dosage, and a failed positive target cannot be retained as a source-only result. This gate is distinct from the structural exposure calculation below.

## 6 · Local inference and global placement on main

The [local main snapshot](../chiasm/src_main/chiasm-main/src/chiasm_core/) implements several interacting paths. PR 20 changes the joint caller and tests. It does not introduce this engine. “Zero tuning” means the caller derives operating statistics from input and exposes no corresponding knobs. The [constants registry](../chiasm/src_main/chiasm-main/docs/constants.md) and code include priors, floors, support limits, numerical tolerances and explicit operating points. There is no parameter-free optimality theorem.

### Local cavity messages

In `cavity_phase.hpp` 200–496, anchor coupling is the sum over shared observations of $\operatorname{sgn}(\ell_{ru}\ell_{rv})\min(|\ell_{ru}|,|\ell_{rv}|)$ with both magnitudes ≥1. Keep absolute strength ≥3.5 and form a maximum-weight spanning forest using rounded signed strengths at $10^6$ scale. A root orientation of +1 and edge signs initialize $\phi_b$. Components have independent signs. Within a component let $d_b$ count anchors within ±250 including self,

$$
J_{rb}=[\ell_{rb}/(2d_b)]_{-12}^{12},\quad
f_J(x)=\operatorname{atanh}\left([\tanh J\,\tanh([x]_{-20}^{20})]_{-1+10^{-12}}^{1-10^{-12}}\right).
$$
$$
v_{br}^{(0)}=\phi_bJ_{rb},\quad
u_{rb}=f_{J_{rb}}\Big(\sum_{b'\ne b}v_{b'r}\Big),\quad
v'_{br}=\tfrac12v_{br}+\tfrac12 f_{J_{rb}}\Big(\sum_{r'\ne r}u_{r'b}\Big).
$$

Only anchors send. Read sums are fixed at sweep start. Stop after at most 300 sweeps or after at least two with maximum change below $10^{-10}$. A read's phase probability uses $\sigma([2\sum_bv_{br}]_{-24}^{24})$ from its strongest absolute component. For local readout subtract the target's outgoing term if present, return 1/2 for absolute cavity field below $10^{-4}$, and use soft counts above the confidence floor. This removes the immediate self-vote. Loopy propagation can still carry dependence. The conditional split correction in `stats.hpp` 463–520 is $\Delta=\log[p_{\mathrm{split}}(a_0\mid a_0+a_1,t_0,t_1)/p_{\mathrm{exch}}(a_0\mid a_0+a_1,t_0,t_1)]$, using a normalized two-orientation beta-binomial mixture against the normalized combinatorial split. It preserves the marginal count evidence. The PR's separate raw joint rescoring call passes empty cavity counts.

### Local alternative assembly

`hap/hapengine.hpp` learns sample laws from drawn chunks. `hap/hapchunk.hpp` 2478–2523 proposes supported compatible edits, observed joint spellings and singleton candidates. It aligns observations against alternative local sequences. These proposals are a finite search space. For local alignment log score $A_{rh}$, placement reliability $w_r$ and phase probability $q_r$, the retained-path emission is $Y_{rh}=1-w_r+w_r\exp(A_{rh}-\max_{h'\ {\mathrm{alive}}} A_{rh'})$. The three raw pair terms in `hap/hapsimd.hpp` 623–694 are
$$
\sum_{r\in m}\log\{p_rY_{ra}+(1-p_r)Y_{rb}\},\qquad
p_r\in\{1/2,q_r,1-q_r\}.
$$

In the ordinary two-copy pair calculation (528–536, 1082–1094, 2117, 2947–3089, 3478–3499, 3649–3661), let $x_{m0},x_{m1},x_{m2}$ be the balance-, relatedness- and stray-adjusted log scores returned by `say` for group $m$ under the even and two oriented assignments. For group misplacement probability $p_m$ and alternative log score $a_m$,

$$
t_j=\sum_m L(x_{mj}+\log(1-p_m),a_m+\log p_m),\quad
U(i,j)=\log\frac{2^{i+j}(s_0)_i(s_1)_j}{(s_0+s_1)_{i+j}},
$$

where $(x)_n$ denotes a rising factorial and $s$ is the previous urn state. For distinct phased alternatives with $i,j$ exclusive changes and probability $\rho$ of losing orientation,

$$
l_{ab}=L\left(\log(1-\rho)+L(t_1+U(i,j),t_2+U(j,i))-\log 2,\ \log\rho+t_0\right).
$$

Otherwise $l_{ab}=t_0$. The score is $l_{ab}+\log P_{ab}$ with the engine's local pair prior. It sums per-place log priors, taking a maximum with alternative compound edit histories when available. Single positive gap length $d$ contributes $\log(\pi_{\mathrm{indel}}/(1+r_{\mathrm{hom}}))+\log(.5)-1.6\log d-\log(2.286)$ in that history calculation. Candidate bounds prune the search and artifact testing may remove hypotheses. Over retained pair log masses $w_{ab}$, form $g_d=L_{\#e=d}(w_{ab})$ for an edit in the winning pair. With artifact log mass $a_e$, the event passes the probability check iff

$$
1-\exp\{L(g_0,a_e)-L(g_0,a_e,g_1,g_2)\}\ge .5.
$$

Other placement and reporting filters still apply. This local calculation and structural placement have different proposal generators. They share learned coordinates and copy information and meet again at reporting.

### Structural prior from exposure, including silence

`sv_exposure.hpp` 17–83 and `channel.hpp` 1424 use acquisition windows **including zero marks**. For weighted histogram entries $(n,k,w)$, define $d=50$, $O=\sum wn$, $e=\sum wk/O$, $q=2B/(dO)$ for covered bases $B$, and $W=\sum w$. With no opportunities the null log odds are infinite. Otherwise,

$$
r(f)=k\log(1+(1-e)f/e)+(n-k)\log(1-f),\qquad
z=L(r(q/2),r(q))-\log 2.
$$

Zero-count terms are skipped. Bisection to machine resolution solves
$$
h(W+2d)=d+\sum w\,\sigma(z+\operatorname{logit}h).
$$
For $D=\max(d,\operatorname{round}(\overline{\ell}))+d$ using mean observed length, $v=(D/d)\log(1-h)$ and structural null log odds $\lambda_0=v-\log(-\operatorname{expm1}v)$. This prior is different from both the nine-cell prior and the target evidence gate.

### Component construction and scoring

* `sv_paths.hpp` 49–65, 848–927 and `caller.hpp` 1956–2059, 2930–2959 use a halo $H=[\lfloor\ell_{99}\rfloor]_{2000}^{25000}$ and word length $1+\lfloor\log_4\max(1,\mathrm{medianDepth}(2H+1)\overline{\ell})\rfloor$. For each internal split $j$ of a completed walk, score only the aligned prefix and suffix, with per-letter increments $\log(4(1-e))$ for agreement, $\log(4e/3)$ for disagreement and zero for unknowns. Skip the inserted substring. Sum these increments to $s_j$. Each class of equivalent shifts has score $L_{j\in\mathrm{class}}(s_j)$. The unique best class is normalized to its leftmost valid representation (`sv_paths.hpp` 111–176). Local walks propose spellings, which are projected and canonicalized across tile boundaries. Duplicate registrations retain the largest log BF. For the assembled component path (`caller.hpp` 384–425), start a new component when the next start minus current end is at least $\lceil\overline{\ell}\rceil$. Extend the end by the maximum right coordinate plus removed length. Direct observations attach by unique greatest positive overlap. Ties or absence of overlap remain distinct. Only assembled edits link components. Compound spellings can carry several labels.
* The local registration path (`sv_flow.hpp` 619–699) combines breakpoint and paired channel log BFs $b_i$ by $\sum_i\max(0,b_i)$ if any is positive, otherwise the largest available $b_i$. For two copies it adds $L(l_1+\delta_1,l_2+\delta_2)-L(l_1,l_2)$ for depth profile log ratios $\delta$. Single copy takes $\delta_2$. The local screen is 6.5 nats. This calculation precedes reconciliation. The code does not solve one global min-cost flow.
* In `sv_placement.hpp` 518–671, let $e$ be the average substitution error across the two strata. For candidate path $h$, counts $c_{hj}$ of starts at mismatch distance $j$ give $M_h=\sum_j c_{hj}[e/(3(1-e))]^j$. The log normalizer is the maximum of the path log masses and $\log n_{\mathrm{ref}}-n_{\mathrm{known}}\log(4(1-e))$. The code uses a machine-precision tail bound. Normalize to $w_h=M_h/\exp(\mathrm{normalizer})$, exposure $E_h=n_h/n_{\mathrm{ref}}$ from available starts. Unknown query letters do not incur mismatches.
* In `sv_genotype.hpp` 9–35, 78–98, 328–414, for each physical template $t$ multiply end contributions $u+(1-u)w_h$ with $u=10^{-Q_{\mathrm{map}}/10}$, zero for impossible exposure. Call the product $W_{th}$. Use geometric mean exposure $E_{th}$ across ends. For template multiplicity $c_t$ and $\eta=\epsilon_{\mathrm{chim}}/(1-\epsilon_{\mathrm{chim}})$ the pair score is

$$
l_{ij}=\sum_t c_t\log\frac{\eta+(W_{ti}+W_{tj})/(E_{ti}+E_{tj})}{\eta+W_{t0}},
$$

taking the inner quotient as zero at zero exposure. Two ends of one template do not vote independently.

Let there be $m$ ordinary paths including reference and $k$ structural paths. For unordered pairs of ordinary paths use null weights $(2-1_{i=j})/m^2$. Under change use $1/(2km)$ per mixed pair and $(2-1_{i=j})/(2k^2)$ per structural pair. One copy uses uniform $1/m$ and $1/k$ on the corresponding diagonal. Subtract the null log-sum from each changed pair's log likelihood plus log weight. Mixed pairs with the same structural path are marginalized over ordinary partners. The log-sum of these normalized masses is $b_{\mathrm{seq}}$. Equal top assignments withhold a unique sequence winner. For each edit, sum assignment masses by dosage and add $\exp\lambda_0$ to zero dosage.

For direct log BFs $b_j$ let $b_{\mathrm{reg}}=\max_j b_j$. The component log BF is $L(b_{\mathrm{seq}},b_{\mathrm{reg}})-\log 2$ when direct evidence exists, otherwise $b_{\mathrm{seq}}$. A registered view has total mass $\exp\lambda_0+\exp b_{\mathrm{reg}}$, event probability $\sigma(b_j-\lambda_0)$ and nonzero split proportional to the two raw alternative likelihoods. If absent, all registered mass goes to zero. Average the two views **in mass space** to avoid multiplying evidence from overlapping observations. With resulting masses $m_0,m_1,m_2$, the joint component requires log BF ≥ $\log1000$, rounded alternative support ≥3, $10\log_{10}(1+(m_1+m_2)/m_0)\ge13$ and unequal positive-dosage masses for a unique choice. Isolated registrations use their own BF and quality checks. See `caller.hpp` 426–510, 552–627, 2097–2113.

Finally `hap_bridge.hpp` 139–152 keeps individual alternatives with absolute length difference below 50. `caller.hpp` 3343–3401, 3561–3605 merges by coordinate, gives structural records priority on identical allele keys and deduplicates. A passing double-replacement or single-copy structural record suppresses overlapping small calls in its interior and same-anchor small indels. A one-of-two structural change preserves possible opposite-copy small edits. The transferable idea is to track which proposals share evidence, marginalize compatible alternatives, and resolve conflicts before committing a state change. No genomic size, rate or error multiplier enters the ASTRA implementation.

## 7 · LPI-431 implementation for kernels #103 Stage 1b

[Issue digest](../../kernels103_graph_intelligence/KERNELS_103_DIGEST.md) · [ASTRA-59](../../kernels103_graph_intelligence/ASTRA59_KERNELS103_REPORT.md) · [ASTRA-61](../../kernels103_graph_intelligence/ASTRA61_GPU_KERNELS103_REPORT.md) · [Results](../../kernels103_graph_intelligence/stage1_gpu_run/results.json)

The readback aggregates only the nine fresh seed-length groups. Arm 0 answered 11/648 with 10 strict paths. Arm 1 answered 69/648 with 63 strict, or 96/648 with 84 strict when Arm 0 decisions and priorities were imposed. Arm 1 parsed all 648 queries, bound 6,197/10,512 required triples and applied 4,079 exact required writes. Its 2,952 WRITE→RETRACT outputs include malformed proposals. Among correctly bound required writes 1,197 were classified RETRACT. All 72 negated questions failed. The [paired rows](../../kernels103_graph_intelligence/stage1_gpu_run/paired_negatives.csv) show all 11 initially intact paths overwritten with the false object. These are two distinct error directions. Neither warrants mapping all negatives to deletion.

### Train and decide

[Module](stage1b_gate.py) · [Integration patch](stage1b.patch) · [Optional matched training](matched_training.patch) · [Copy builder](prepare_stage1b.py)

Keep the typed Arm 1 reader, 160-byte clause, recurrent states, six tags, query parser, priority and 32-slot ledger. At clause closure mask padding before counting predicted roles. Let $S=1$ iff exactly two entity tags and one relation tag win. Sort the two entities by ascending destination minus source logit, breaking ties by original order as in `extract`. Gather the actual three 64-wide word states $(s,r,o)$. If malformed zero all three and keep $c$. No gold offsets, allowed-word list, supplied relation class, graph answer or test label is an input. The priority margin is unchanged.

Use the existing four output rows $W,b$ in harness order **WRITE, REJECT, RETRACT, ABSTAIN**. WRITE includes current assertions and authorized corrections. REJECT includes explicit denial, unsupported quotation and conjecture. RETRACT requires a previously valid fact now discontinued. ABSTAIN covers unresolved cases and background. The action order differs from the three-class replay. The original harness groups explicit denial, quotation and conjecture under one REJECT target. It distinguishes them in branch reports, without a fifth output logit.

$$
v=\arg\max(Wc+b),\qquad h=c+\operatorname{GELU}(P[c,s,r,o]),\qquad f=Wh+b.
$$

$v$ is a detached clause-only vote from the shared readout. Use a 2×4×4 integer buffer $H_{syv}$ of previous training blocks indexed by predicted validity, **true operation** and vote. For $J_{syv}=H_{syv}+1/2$ and a dot denoting summation,

$$
\pi_y^{(s)}=\frac{J_{sy\cdot}}{J_{s\cdot\cdot}},\quad
C^{(s)}_{yv}=\frac{J_{syv}}{J_{sy\cdot}},\quad
z_y=f_y+\log\pi_y^{(S)}+\log C^{(S)}_{yv},\quad
p_y=\operatorname{softmax}(z)_y .
$$

The selected prior equals the smoothed population frequency times its own probability of the observed selection state, renormalized. Each row of $C$ models a separate direction. In particular a RETRACT vote has different likelihood under WRITE, REJECT, RETRACT and ABSTAIN. For two proposed actions $y,z$, their log odds are the difference of residual scores plus the log prior ratio plus the log ratio of their specific vote likelihoods. No uniform division of an aggregate error is used.

The clause vote and $h$ share evidence. For coherent conditional modeling the desired residual is $\log p(h\mid y,S,v)$ up to a class-independent term, equivalently $\log p(y\mid h,S,v)-\log p(y\mid S,v)$ plus a common term. We train the residual with the offset **inside** the loss from the start. This avoids treating the two readouts as independent calibrated posteriors. A linear residual with shared weights is a modeling restriction. Its consistency and calibration are unproved. No correction is bolted onto frozen ASTRA-61 posterior logits.

$$
\mathcal L=\mathcal L_{\mathrm{tags}}^{\mathrm{original}}
-\frac{1}{\max(1,|I|)}\sum_{i\in I}\log p_{i,y_i},\qquad
I=\{i:\ y_i\ne-100\}.
$$

The original weighted six-tag loss is unchanged. Exclude terminal queries from the operation loss and histogram, retain malformed nonqueries, then increment the histogram **after** computing the batch logits and loss. Argmax selection and vote are detached. Gathered states still receive gradients. Evaluation freezes counts, takes the highest adjusted logit and passes it to the original decoder. Invalid operands cannot mutate the ledger. REJECT and ABSTAIN preserve it. RETRACT still deletes by key, so a stale object remains a risk. An object guard would be a distinct intervention. No ASTRA-58 score threshold or class frequency is carried into training.

The buffer costs 32 int64 entries (256 bytes). It estimates an evolving training stream, including early weak predictions. A future held-out calibration split could measure drift. Do not fit this table on evaluation clauses. The bias-free $64\times256$ projection adds 16,384 trainable parameters. Narrowing both feed-forward maps from width 256 to 128 saves $2(64)(128)=16,384$. Total **124,618**. The vote, sorting, gathers and table access add operations. Parameter equality leaves runtime and energy to be measured.

### Next short-run comparison

`prepare_stage1b.py` checks the source manifest and creates a new directory only. Default training is byte-identical to the old schedule. `--matched` replaces exactly five archived fillers after the query in every 32-row block, for every arm, by a shuffled same-triple quintet generated solely from training names and training surface forms. These are affirmation, negation, conjecture, quotation and retraction. The generator uses the original training tail forms with a mentor relation. This limits the added contrast's relation diversity. `--control` keeps the old gate. Use matched head versus matched control to avoid attributing a change of training data to architecture. Compare default head to the original schedule as a separate ablation. Keep the three seeds and 384 updates. [Matched split pins](MATCHED_SPLITS.json) retain the original evaluation and annotation hashes. Only the matched training hashes change.

Report both directions of false mutation, exact and conditional writes, true corrections and live deletions, separate denial and ambiguity counts, strict chains, and losses on intact negative pairs. Keep the existing seed-by-length promotion checks, including correct and strict answers above Arm 0, ≥80% exact writes and live edits, ≥90% explicit rejection, ≤3% false commits and current-to-retract, ≥80% fresh ambiguity abstention, latency, memory and both energy checks. A missing whole-system measurement still blocks promotion. This implementation has **no Stage-1b efficacy or hardware claim**.

## 8 · Verification and reproduction

Run in this output directory with the original sibling inputs. The commands below use CPU only. The first three Python commands use the standard library. The source audit additionally calls Git for local diff verification. The integration test uses the installed PyTorch interpreter with accelerator visibility disabled and the system `patch` command.

```bash
export CUDA_VISIBLE_DEVICES='' HIP_VISIBLE_DEVICES='' ROCR_VISIBLE_DEVICES=''
python -I -B -W error evidence_audit.py
python -I -B -W error run_r4.py
python -I -B -W error mutate_ascertainment_gate.py
"$HOME/.venvs/aletheia-gpu/bin/python" -I -B test_stage1b.py
sha256sum --check --strict --quiet SHA256SUMS
```

To prepare the two matched copies without launching a run, use new destination paths.

```bash
python -I -B prepare_stage1b.py stage1b-matched --matched
python -I -B prepare_stage1b.py stage1b-control --matched --control
```

* [R4 receipt](R4_PARITY.json) covers `-I -B`, `-I -O -B` and `-I -B -W error`. All six replay products and command outputs matched byte for byte. The AST scan found zero bare assertions in the delivered Python files. The unchanged upstream diff includes upstream regression test text.
* [Exact fixtures](test_gate.py) check hand-computed posteriors, blocked routes, boundary ties, both budgets, held-bank access, archived matrices, tie-aware ROC/AP and deterministic versus fractional optima. All counts, posterior operations, rates and budget comparisons use integers or `Fraction`. Original binary64 scores and the original log-sum-exp operation are retained. Fractional results serialize as exact strings.
* [Mutation suite](mutate_ascertainment_gate.py) killed **46/46** curated first-order semantic substitutions, zero survivors ([receipt](MUTATIONS.json)). A spare-budget single-atom case exposed the need to forbid taking the same atom twice. Syntax errors and unexpected runtime exceptions are not counted as kills. The 100% claim applies only to this enumerated suite.
* [Integration test](test_stage1b.py) and [receipt](STAGE1B_TEST.json) cover 6,480 tag/padding combinations against the production decoder, endpoint swaps, null proposals, ignored query labels, nonzero projection gradients, a width-64 three-step CPU fit on matched training rows, frozen counts, ledger parity, suffix causality, both harness smoke banks and all 1,152 matched blocks. The test prepared disposable copies. Primary inputs were read only.
* The [browser edition](ASTRA62_CHIASM_TRANSFER_REPORT.html) has native MathML and an interactive view of the survivor scores. [Render script](render_report.sh) rebuilds it locally with Pandoc and Python.
* [SHA256SUMS](SHA256SUMS) covers the deliverables and upstream reference files. The pre-existing task brief and live session log are outside the generated package.

**Decision.** Keep EXP-LPI432B failed. The justified obstruction concerns the four-cell representation on OOD-55. The evidence supports testing the proposal-conditioned gate against matched controls and carrying a frozen-score calibration control forward to fresh data. It does not support declaring a trained encoder mathematically indispensable.
