# W18-P2 · Stage 2 mathematical, empirical and citation referee report

**MAJOR_REVISIONS · 6 CRITICAL · 8 MAJOR · 3 MINOR**  
20 December 2026 · Internal handoff for Stage 3 · No edits to the manuscript, bibliography or submission.

**Decision.** The strongest result is the gap between an effective activation intervention and an unsuccessful precision prescription. Restoring live final Value sends every lost target win back to the source ID in these trials. Protecting the proposed branches at equal budget loses to the inverse assignment. Uniform allocation minimizes prose KL at both budgets on both checkpoints. The best extended 2-bit down-projection objective differs by checkpoint. This is enough for a focused paper once the causal scope, statistics and proofs below are fixed. Do not submit the current draft.

## 1. Prioritized edit register

This is the complete count of findings. The sections below supply the evidence and exact changes for these IDs. T and M denote line numbers in the supplied `paper.tex` and `paper.md`. Apply every scientific change to both.

| ID | Severity | Edit and acceptance test |
|---|---|---|
| C1 | CRITICAL | T28, 144–167, 174–182 / M7, 101–124, 130–142. Replace the incomplete Base-only account with §4. Identify both **1.5B** checkpoints. Remove all pending markers, stale negatives and claims of full dissociation replication. |
| C2 | CRITICAL | T51, 88, 92–102 / M29, 58, 62–72. Correct the intervention positions, XOR denominator, doubling claim, random counts and Q direction labels using §3. Require separate counts per model or direction with denominators. |
| C3 | CRITICAL | T28, 37, 104–138 / M7, 15, 74–95. Substitute §5.1. Prove convexity of winner regions, specify tie priority, separate endpoint deductions from actual replay. Remove strict logit gaps inferred from IDs. |
| C4 | CRITICAL | T158, 178 / M115, 138 and new allocation argument. Use §5.2. Delete the receipt's cross-metric threshold test. Never claim measured sensitivities established why a split lost. |
| C5 | CRITICAL | T156 and new calibration analysis / M113. Use §§4–5.3. Include RMSNorm, the softmax Fisher matrix and the distinction between the implemented Gram proxy and KL. Rule out an exact temperature-only explanation. |
| C6 | CRITICAL | T28, 35–37, 57–65, 92–98, 174–182 / M7, 13–15, 35–43, 62–68, 130–142. Remove causal identification of a unique knee, a universal division of labor, the mechanism in ChainSearch, and any implied quantization gain from freezing. Foreground the two failed steering hypotheses and the failed precision prediction. |
| M1 | MAJOR | T43–47 / M21–25. Use §3's framed panel, log1p, one-sided permutation, matching token mask, and directional derivative definitions. Correct the frozen-denominator range. |
| M2 | MAJOR | T57–71, 98 / M35–49, 68. Specify the donor fit, receiver selection, native prefix, 30-row reference, both distinct factorial contrasts and raw oracle ranking. Attribute per-case positivity to the correct run. |
| M3 | MAJOR | T63, 174 / M41, 130. Repair the reachability witness and scope the state count. Separate exact enumeration from the external AUROC. |
| M4 | MAJOR | T142–158 / M99–115. Give the exact quantizer, scoring, calibration, nominal budget, SURG mapping, reuse of scores and replay limitations in §§2, 4. |
| M5 | MAJOR | T123–138, 146–158 / M88–95, 103–115. Use the four figures in §7. Do not draw unmeasured clipping losses, interpolate wins as exact switching times or assign replay error bars. |
| M6 | MAJOR | T33–35, 184–187 / M11–13, 144–171 and bibliography. Apply all metadata corrections and relevance decisions in §6, add the verified sources near the claims, and fix the nested bibliography. |
| M7 | MAJOR | T174–182 / M130–142. Separate exact statements, observed interventions and unresolved transfer. Publish the sample units, ceiling effects and limits on inference. Require fresh holdouts before comparative generalization. |
| M8 | MAJOR | T28, 33–39, 53, 140–182 / M7, 9–17, 31, 97–142. Restructure the abstract and main results as in §8. Move unrelated portals and exploratory ancestry out of the main argument. |
| N1 | MINOR | T15–22 / M1–3. Shorten the title per §8, preserve the verified byline and synchronize the date. |
| N2 | MINOR | Throughout. Use zero-based layer numbers, explicit B and I columns, one notation for the RMS divisor, full-precision calculations and consistent display rounding. Remove unsupported rhetorical intensifiers. |
| N3 | MINOR | Final pass. Resolve section references after reordering, typeset one proof terminator, check float widths and bibliography case protection, run the two-format hygiene checks in §8. |

## 2. Evidence chain and replication limits

All relative evidence paths start at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` unless a different root is given. These locators and internal IDs are for the editors only. I used local snapshots exclusively. No new model training or inference was required for this review. I recomputed results from archived arrays, reran the small exact reachability checker, inspected scoring and intervention code, and checked on-disk bytes. This is an audit of the archived runs.

Four paths in the brief were absent under those names. The following are the actual sources matched by content and experiment. Do not cite nonexistent filenames.

| Requested basename | Local evidence used |
|---|---|
| `RECEIPT_W18A_VALUE27_SEGMENT.md` | `RECEIPT_W18A_SILIQUANT_BRAID.md`, `w18a_results.json`, `scripts/probe_w18a_siliquant_gate_value_braid.py`. Only the interpolation experiment is complete in this file. |
| `RECEIPT_W18A5_SILIQUANT_CIRCUIT.md` | `RECEIPT_W18A5_SILIQUANT_CACHED.md`, `w18a5_results.json`. Incomplete historical Base run. |
| `RECEIPT_W17B_CHAINSEARCH_PORTAL.md` | `RECEIPT_W17B_ARXIV_2610_25464.md` and `w17b_arxiv_2610_25464/` including v2 text, metadata and exact checker. |
| `ML_BREAKTHROUGHS_WRITEUP_V16.md` | `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V16.md`. Relevant narrative in chapters 4–6, 8–10, 14–15, 18, 21, 25–27. Use only the verified quantities below in the paper. |

Also checked `RECEIPT_W18A5C_COMPLETE.md`, `SOP27_WHY_PEEL_W18A5C_COMPLETE.md`, `SOP27_WHY_PEEL_W17C_E1_E3_BEDROCK.md`, `SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md`, `RECEIPT_W18_LXE2_SIBLINGS_AND_SOP26.md`, `REPORT_W18_LXE2_SIBLINGS_DEEP.md`, the Stage 1 citation audit and the primary data behind those notes. The narrative loses precedence wherever it conflicts with a measurement or code path.

### Byte and score verification

| File or comparison | Recomputed SHA-256 |
|---|---|
| `w18a5c_B_r{1,2,3}.json`, all identical within B | `9d20e3acdd804f89f52e8fd1fadf821e0760014e256f306467bc5ab649132abc` |
| `w18a5c_I_r{1,2,3}.json`, all identical within I | `7ff0720a025a282cfe812bd35e330823dd08f605dc83920b553cdc977e863594` |
| `w18a5c_results_complete.json` | `9bc77e74fc7668d6f090045d626a2dc950f50b42dc677b651e1ff51b450cc41c` |
| `scripts/probe_w18a5c_fast_cached.py` | `3f5947521a746c32be3435b7ccc2862a6626f63490ea5c9ef7c330aff0afefde` |
| `w16a_results.json` and three `w16a_work/r4_*.json` | `017245b214d61e5a5a3767b9721b9b405253d564f378657177239b2708794f19` |
| `w17a_results.json` and three `w17a_work/r4_*.json` | `65c5b60a808a13ab908ba4ad3094098fa4627c5d5c1077e7b856a67b37c0db29` |
| `w18a_results.json` and three `w18a_work/r4_*.json` | `e8cb67bd5b192059ecd093394eb1e71f0b02a863f723aa18d02a2a97a3bc4e8c` |
| `w17b_arxiv_2610_25464/r4_{1,2,3}.json` and rerun checker stdout | `b08ae425d85c6c316fdfc81665627012c1fd51f229b77cb9b369f45fda0548b6` |

All nine files in `w17c_peel8_deep_theory/R4.sha256` passed. The draft prints **no** SHA digest. T166/M123's partial-hash status is obsolete. Retain the hashes in the reproducibility supplement with public artifact names. The hash of the driver alone does not pin its imports. Archive the imported probes, dependency versions, checkpoint revisions, tokenizer and the exact panels too.

For the complete suite, set `C = json.load(open("w18a5c_results_complete.json"))`, `R(m) = C["models"][m]` and `D(m) = R(m)["models"][m]` for `m in ("B","I")`. The per-run digest covers **R**, including the final newline in sorted compact serialization. Both outer model records equal their run files. All three status fields say `COMPLETE`. Compared original bytes within checkpoint and verified the embedded `r4_parity` entries. The recorded modes are `-I -B`, `-I -O -B` and `-I -B -W error`. The finish script reused a completed first Base run. Six artifacts establish deterministic agreement in this setup. They supply no independent samples, random seeds, confidence intervals, device portability or speedup estimate. Do not print a 10× claim without matched timed baselines.

Each `D(m).verification` contains 12 zero maximum absolute differences. Eight cover FP32 replay from after layers 23 and 26, hidden states and logits, prose and arithmetic. Arithmetic compares scored positions with zeros elsewhere for hidden checks. Four compare the down-only shortcut's hidden outputs against layer replay, both panels, FP32 and the first quantized matrix only (3-bit RTN). The driver checks that quantized shortcut once. Avoid claiming independent full forward comparisons for every condition. Identical bit width and identical vectors of 70 selected scales trigger score reuse. The 15 labeled down-projection rows per checkpoint represent 12 distinct bit/vector settings. `D(m).E3` duplicates `D(m).grids.legacy`.

I checked all 56 labeled FP32, isolated, paired and clipping observations for panel sizes, correct counts, accuracy, PPL = exp(NLL) and ΔNLL. All 298 common arithmetic, test-score and ΔNLL scalar fields of the incomplete Base file agree exactly with the complete artifact. Alpha means and all pairwise selection disagreement counts were recomputed from the 70-element vectors. Numbers in the replacement tables are rounded once to six places from the complete file. All comparisons use unrounded values.

## 3. Numerical errata and claims that survive

This ledger covers the two bodies together. The abstract repeats the items below. The theorem constants are audited in §5, the printed reference numbers and dates in §6. T65 adds an unsupported survival inference beyond M43. Both versions need the same causal limits.

### 3.1 Fingerprints and feedback · T28, 39–51 / M7, 17–29

* **Cohort.** `w8a_results.json`, `models/items/groups/frames/schema.cross`. Five checkpoints, three lineage groups. Q = Qwen2.5-0.5B Base (24 layers), B and I = Qwen2.5-1.5B Base and Instruct (28 each), S = SmolLM2-360M, H = Hone-0-v2-600Cell-Muon-125M. There is no 0.5B Instruct intervention or quantization result here. The feedback decomposition below uses only Q, S and H. The seven cross-family pairs are QS, QH, BS, BH, IS, IH and SH. They share models.
* **Stimuli.** The 64 strings are 16 integers (0–9, 10, 13, 17, 42, 100, 256), 10 true and 6 false formulae, 20 putatively monosemous nouns and 12 polysemous controls. Drop “single-digit” for the 16 and “matched” unless the matching variable is documented. Bare and `Input: ` frames differ in position and tokenization. Avoid claiming semantic unambiguity.
* **Global/local change.** Equal-weight the seven pairs after within-pair depth matching. In `framed.pairs[p].all.middle_deltas` use zero-based [1][0] and [1][2] for post-MLP minus post-attention centered CKA and mKNN@5. Centered CKA is the Frobenius inner product of the two centered Gram matrices divided by their Frobenius norms. For each item mKNN@5 uses the size of the intersection of the two cosine-neighbor sets divided by five, excluding self and ordering ties stably, then averages over items. Means +0.003310489438 and −0.004406452922 round to +0.003310 and −0.004406 with both 7/7 signs verified. Removing the 16 leading uncentered singular directions gives [3][0] mean −0.001447670866, only 4/7 negative. Bare raw CKA mean −0.000166456774. Specify that the **mean** flips. The seven signs are descriptive.
* **Digit geometry.** `w9a_results.json`, `number.{Input,Number,Value}D1.models[m].full.stage.middle`, index `[1][0][1][0]` in `value`, `p` and `p_two`. Ten single-token digit targets, shared framing text, distinct digit characters, 45 dependent dyads. Middle native Spearman correlation of squared Euclidean distance with $|\log(1+i)-\log(1+j)|$ is 0.906310337–0.937420025 (printed 0.9063–0.9374) over 15/15 model–frame cells. Ordinary log is undefined at zero. All upper-tail exceedance counts are zero in 500 item permutations, seed 2100901, so each upper-tail Monte Carlo p is 1/501, two-sided 2/501, unadjusted. These are discrete per-cell p-values. No independent-dyad, independent-cell or multiplicity claim.
* **Static comparison.** `w10a_results.json`, `panels.{Input,Item}D1.pairs[p].depth.value[0]` using `cross_family`. Three-PC Procrustes $R^2$ at lookup 0.813054670–0.988737025 in each framed set, upper-tail 1/501. The reported 0.813–0.989 is correct here. Bare D1 spans 0.411886914–0.988737025. This is a different statistic and frame set from the 15 correlations. It establishes shared geometry before attention for these inputs, without establishing a causal magnitude code.
* **Gain and cosines.** For a fresh write $a\ne0$ and feed-forward map $F$ including the second normalization, define $g=a^\top[F(x+a)-F(x)]/\|a\|^2$. `w6b_results.json → models.qwen05.mid.nonbos` and `w7a_results.json → models.qwen05.mid.direct.nat` give mean −0.402749 and fraction with $g<0$ of 0.996651786 (3,572/3,584 token–call observations, 16 prompts × 14 scored positions × Q layers 4–19, excluding position zero). T47's +0.053 and −0.154 mix a cosine, a different mask and a gain. For one consistent mask use **mean cosine +0.053168 without the write and −0.152645 with it** (`base_cos` and `raw`, three places +0.053 and −0.153). The −0.154 comes from `mid.all.raw` = −0.153634. Do not describe every negative observation as having the mean gain.
* **Finite effect versus derivative.** For Q, S, H in that order, `w7a_results.json → models.*.mid.direct.{frz,nat}.mean` gives frozen/native gain ratios **97.4453%, 95.3014%, 130.9223%**. V16's 95–97% summary misses H. The denominator is frozen at $x$. A finite difference contains higher-order effects. `w7b_results.json → models.*.mid.gains.value / jac` gives **94.5552%, 85.9240%, 79.5318%**, consistent with 94.6%, 85.9%, 79.5%. These are ratios of signed mean directional gains across 3,584, 4,928 and 1,920 observations respectively. They are neither shares of a matrix norm nor universal causal shares.
* **Product rule.** With $u=\Gamma_2 x/r(x)$, $\dot u=\Gamma_2 a/r(x)$ for the frozen divisor, $g_0=W_g u$, $v=W_u u$, $s=\mathrm{SiLU}$, the branch derivative is
  \[
  W_d\{\operatorname{diag}(s(g_0))W_u+\operatorname{diag}(v\odot s'(g_0))W_g\}\dot u .
  \]
  Compare each term's projection onto $a$ divided by $\|a\|^2$. For the live normalization the input derivative also has a radial term. `w7a_results.json → models.*.behavior` yields mean `cancel_off.kl / matched_orth_null.kl` = 1.994748, 1.807346, 3.169482. Use “1.81–3.17 times the matched-control KL”. The live edit removes $\min(g,0)a$ at middle calls after position zero. The matched draw is norm-matched and orthogonal to $a,x$. Predictive KL measures a distribution change, without assigning a benefit.
* **Deletion scope.** `w14a_results.json → models[m].q.{panels,raw,flips}` and `scripts/probe_w14a_unembed_scalpel_and_q_inversion.py` lines 110–177. T51/M29's operands-only explanation is reversed by its own control. The successful all-layer live deletion acts at positions **0–3 inclusive**, covering the two operands and intervening formatting/operator tokens. Q digit SUB excludes $a=2b$ and has **32** prompts. Native 20/32, deletion 27/32, seven gains, zero losses. All twelve native errors predict token 16 (“1”). The same seven fixes occur with the Value term and only one with Gate (21/32). Raw indices 38, 41, 46, 57, 63, 64, 69 are repaired, with 69 the Gate fix. The branch split averages the two finite product replacement orders, applying a branch coefficient when total $g<0$. For changes $\Delta s,\Delta v$, use $\Delta(sv)=\bar s\Delta v+\bar v\Delta s$ with endpoint means, followed by down projection and projection onto the write. This differs from the derivative above.

| Checkpoint and digit panel | Native | Positions 0–3 | Operands 0 and 3 only | Value term | Gate term |
|---|---:|---:|---:|---:|---:|
| Q SUB, 32 | 20 | 27 | **17** | 27 | 21 |
| B ADD, 36 | 34 | 21 | 21 | 25 | 31 |
| I ADD, 36 | 35 | 26 | 29 | 30 | 34 |

The 34→21 and 35→26 results hold for the broader deletion. Comparing a SUB result at one size to ADD at another confounds task with checkpoint. B and I both lose ADD accuracy here. Their corresponding filtered digit SUB scores remain 32/32 after the broader deletion. This is insufficient evidence for a Base–Instruct sign inversion.

### 3.2 Edit decomposition and external comparator · T28, 53–65 / M7, 31–43

**Reproducible definition.** Use `scripts/probe_w13a_changed_code_and_prefix_q.py` (panels, design, centroids and swaps), `scripts/probe_w14a_unembed_scalpel_and_q_inversion.py` (spaces and contrast) and `w16a_results.json → models[m]` (basis, swaps, controls). Index layers from zero. At the last token after MLP23 take 36 digit ADD states $H$, with positive operands summing to 2–9. For the two concatenated operand one-hot matrices $X$, compute $(I-XX^+)(H-\bar H)$. Average residuals by sum $k$ to get $\mu_k$. Inject $\mu_{\rm target}-\mu_{\rm source}$ into the corresponding word SUB recipient. The word format uses two demonstrations. Retain $3\le a\le9$, $1\le b<a$, $a\ne2b$, $a-b\in\{2,\ldots,8\}$. There are 25 owners, six other answers per owner, 150 directed swaps per checkpoint with the same design. Native prefix keys and values remain fixed. Score the unrestricted argmax against the **spaced** target word. A steering “win” can be a deliberately wrong arithmetic answer. Keep separate from clean accuracy.

Let $R$ be 10 digit, 10 spaced and 10 bare number-word head rows, $p$ the orthogonal projection of the edit into their row span, $n$ its complement. Numeric QR gives ranks 30 in 1,536 dimensions and 60 for the vertically stacked $[R;R\Gamma]$ on B and I (QR diagonal guard $10^{-9}$). The full vocabulary head has 151,936 rows. Raw orthogonality only guarantees $Rn=0$ in exact projection. It need not give $R\Gamma n=0$ or invisibility after the suffix. The pooled energy ratios $\sum\|p\|^2/\sum\|p+n\|^2$ are 0.260033185 and 0.256722124, supporting 26.0% and 25.7%.

| Input edit, each out of 150 | B | I |
|---|---:|---:|
| Clean | 0 | 0 |
| Full | 30 | 48 |
| Original parallel | 0 | 0 |
| Original perpendicular | 0 | 0 |
| Parallel rescaled to full norm per swap | 70 | 93 |
| Perpendicular rescaled to full norm per swap | 0 | 0 |
| Parallel plus random perpendicular | 0 | 1 |
| Random parallel plus perpendicular | 0 | 0 |

At gains 0.5, 1, 1.5, 2, 3 the parallel counts are B (0, 0, 18, 76, 127) and I (0, 0, 29, 102, 130). The perpendicular counts are B (0, 0, 1, 8, 29) and I (0, 0, 3, 14, 34). Five samples cannot establish smoothness. Each random control uses one fixed draw. Full and matched-parallel successes overlap in 26 B and 44 I cases. Four full-only wins in each checkpoint survive this comparison. **Two simultaneous components are unnecessary to achieve the aggregate count at equal energy. Norm alone is insufficient.** Those are the hypotheses tested in the steering controls. Do not call these components Gate and Value or conflate the experiment with the later Value interpolation.

For target-minus-original-word logit gap $m$ define $J=m(p+n)-m(p)-m(n)+m(0)$. It is also a log-odds contrast at unit temperature. `controls.full.interaction_word` gives B +2.818163331349689 and I +3.9879514503479, supporting both precisions in the draft. The per-case signs are from `w14a_results.json → models[m].E1.tests.D_ADD_to_W_SUB.h23["1.0"]`, subtracting `both` and `perp` margin shifts from `full`. Counts positive are 149 and 150, means +2.818160076 and +3.987946885. Top IDs replay. These two sets of means differ slightly at FP32 precision. Do not claim the same archived per-swap logits. For a single source at three decimals use the latter for both signs and means.

`w17c_peel8_deep_theory/analysis.json → derived[m].controls.cross_route.clean_fraction` gives 98.927114% and 98.373340%, consistent with 98.93% and 98.37%. For each residual input compute the mean word margin with forced parallel-Gate/perpendicular-Value trajectories minus the mean with perpendicular-Gate/parallel-Value trajectories at layers 24–27. Divide this gap on clean residual input by the gap on full input. The externally supplied branch trajectories carry edit information. This ratio measures a confound in a synthetic intervention. It cannot isolate a natural mediator or establish that the perpendicular component crossed a SiLU knee.

**ChainSearch.** `w17b_arxiv_2610_25464/paper_v2.txt` lines 134–144, 155–188, 241–282, 726–730 report a 3-million-parameter transformer with pretraining and fine-tuning and approximately 0.94 end-of-trace test AUROC (Fig. 2). Describe inconsistent improvement under tested additive steering. We do not replicate the probe or identify its failure mechanism. A simple logical counterexample suffices. A downstream decision may ignore a coordinate that copies an already computed correctness signal. A probe of that coordinate can be perfect while an intervention on the copy leaves the decision unchanged.

For the verified finite check, start at **[3,6,10,10,50,75]**, target 425. The move $6+75=81$ gives [3,10,10,50,81]. The exhaustive DFS from **that dead state** visits 2,459 sorted multiset states including the root, without BACK. It checks membership at every node, permits unused inputs, considers all index pairs, addition, multiplication, positive difference and either exact positive integer quotient. Each move reduces cardinality, so induction on size proves completeness. Alternatively $10\cdot50=500$ **from the initial state** gives [3,6,10,75,500], from which only $500-75=425$ is required. The draft incorrectly spends 50 from a state lacking it. The six-leaf ordered, labeled, full binary syntactic count is $6!\,C_5\,4^5=720\cdot42\cdot1024=30{,}965{,}760$ before legality, early stopping or deduplication. Neither this count nor the DFS certifies any trained-model result.

### 3.3 Branch interventions · T69–102 / M47–72

At fixed full edit define $M_{gv}$ as the mean final target-word minus source-word logit using clean (0) or live (1) post-SiLU Gate and up-projection Value. In `w16a_results.json → models[m].controls` the four corners 00, 10, 01, 11 are `freeze_mlp_L_full`, `freeze_value_L_full`, `freeze_gate_L_full` and `full`, field `margin_word`. Other computations stay live. The T71/M49 differences and $X=M_{11}-M_{10}-M_{01}+M_{00}$ are correct. This $X$ differs from the input contrast $J$. Recomputed from unrounded margins, **all 40 printed cells round correctly**. The following is the six-place audit trail, with columns in the order used by the paper.

| Layer | Model | G₀ | G₁ | V₀ | V₁ | X |
|---|---|---:|---:|---:|---:|---:|
| 24 | B | +1.771861 | +2.142595 | −0.286097 | +0.084637 | +0.370734 |
| 24 | I | +2.524155 | +2.885883 | −0.374129 | −0.012402 | +0.361727 |
| 25 | B | −0.624810 | +1.383975 | −1.351207 | +0.657578 | +2.008785 |
| 25 | I | −1.160803 | +1.495417 | −1.781541 | +0.874678 | +2.656220 |
| 26 | B | +1.541819 | +2.463001 | −0.115673 | +0.805509 | +0.921182 |
| 26 | I | +2.289081 | +3.454867 | −0.195709 | +0.970077 | +1.165786 |
| 27 | B | −1.238730 | +0.622509 | −4.120052 | −2.258813 | +1.861239 |
| 27 | I | −0.849977 | +1.589324 | −4.901042 | −2.461741 | +2.439302 |

* **L25.** MLP freeze gives 28 B and 50 I, versus 30 and 48 live under the edit. Both isolated restorations reduce the mean margin. Both conditional effects reverse. The combined change $M_{11}-M_{00}$ is about +0.033 B and −0.286 I. A positive mean interaction alone does not prove XOR. Using the four top-ID vectors, opposite diagonals repeat two different IDs for **1/150 B** (index 129) and **5/150 I** (59, 79, 83, 93, 98), never “1/5 of swaps”. For these two labels, an additive per-label score would make their difference $d_{00}+d_{11}=d_{01}+d_{10}$. The winning diagonal for the first label gives two nonnegative differences and the other two nonpositive. Under a fixed total priority at least one diagonal must be strict. Contradiction. This rejects an additive score explanation of these ID patterns in ideal arithmetic, without locating the nonlinearity.
* **L26.** Live Value with live Gate helps on average (+0.81, +0.97). MLP freeze gives 1 B and 3 I wins. `freeze_mlp_26_full.interaction_word` gives +0.770875683 and +1.171096058. Reductions $100(1-J_{\rm frozen}/J)$ are 72.6462% and 70.6341%, agreeing with rounded 71–73%. Gate26 alone frozen gives 2 and 5 wins. Freezing all late Gates gives 0 and 0 versus 35 and 42 when freezing all late Values. These perturbations remove signal and slope as well as adaptation. The reductions are intervention contrasts and cannot be summed as percentages of unique mediation.
* **L27.** Value freeze 63 B and 75 I, whole MLP freeze 63 B and 78 I. Ratios to live are 2.100 and 1.5625 for Value, 2.100 and 1.625 for MLP. Only B more than doubles. Restoring live Value removes 33 and 27 wins, adds zero in each model, and yields the original spaced word on all 60 losses. These are token IDs. No per-case strict endpoint margin certificate is in the interpolation vectors. Among the lost cases, the target has the lower ID in 14 B and 7 I swaps, and the source has the lower ID in 19 B and 20 I swaps. Under first-index tie breaking the higher-ID winner must beat the lower-ID rival strictly, but the other endpoint can tie.
* **Actual head.** `w17a_results.json → models[m].E1.extra` labeled by `E1_names.extra`, mean over 150 swaps per checkpoint. Live minus frozen target logit −0.865524 B and −1.339968 I, source +1.393289 B and +1.121773 I. Entropy frozen → live 0.792895 → 0.596166 B and 0.510513 → 0.473937 I nats. All printed three-place figures pass. A changed top ID excludes uniform positive rescaling as the sole operation. The mean entropy decrease need not hold on every loss. Keep these swap diagnostics separate from prose quantization.
* **Coordinates.** In the same file use `controls.D_ADD_to_W_SUB.*.hits`. Static ranking is descending $|[(\bar E_{\rm word}-\bar E_{\rm digit})W_d]_j|$. The per-case order is ascending $s(g)_j(v_{\rm live}-v_{\rm clean})_j[(E_t-E_s)W_d]_j$, a raw-head label-informed score that omits the final norm and gain. Freeze the first $k$ coordinates to the paired clean values. All Gates stay live.

| Order | k | B hits /150 | I hits /150 |
|---|---:|---:|---:|
| Live | 0 | 30 | 48 |
| Static | 64 | 33 | 51 |
| Random, three seeds 2101701–2101703 | 64 | 30, 30, 30 | **47, 48, 48** |
| Dynamic oracle | 1 | 51 | 71 |
| Dynamic oracle | 4 | 66 | 79 |
| Dynamic oracle | 64 | 74 | 85 |
| Dynamic oracle | 1024 | 84 | 94 |
| All coordinates | 8960 | 63 | 75 |

The static rule gains three in each checkpoint and exceeds all three random counts. Delete “indistinguishable”. Three draws cannot demonstrate equivalence. The top-64 rule fails to recover most of the all-freeze change. An oracle subset beating the all-freeze result supports heterogeneous contributions under this intervention. Neither distinct helper circuits nor the impossibility of any static sparse set follows.

**Depth check.** `w17a_results.json → models.Q.controls`. Q is the 24-layer Base checkpoint with injection after MLP20. Columns below change the answer alphabet, keeping ADD as donor and SUB as recipient. The forward scores are **1/150 and 9/150**, never 1/104 or 9/127. Each reverse count also has denominator 150.

| Q intervention | Digit ADD → word SUB | Word ADD → digit SUB |
|---|---:|---:|
| Full edit | 3 | 119 |
| MLP22 frozen | 1 | 104 |
| Value23 frozen | 9 | 127 |

The corresponding reverse full → final Value freeze counts on B and I are 111→122 and 104→116. “Reverse” here does not reverse the arithmetic operator. The Q pattern offers limited same-family support with only three forward baseline wins.

## 4. Replacement package for the four pending items

Delete T160–168 / M117–124, including the introductory marker. Insert §§4.1–4.2 at the respective results and methods locations. Put the verified parity statement from §2 in reproducibility, with internal names removed. Use §§5.2–5.3 for the last item's mathematics and §7 for the figures. Delete the now-obsolete Base-only claims at T28, 144, 152, 156, 174, 178, 182 and M7, 101, 109, 113, 130, 137–138, 142. These four replacements cover replication, the expanded grid, replay parity and the clipping/variance findings.

### 4.1 Methods and legend required with the tables

* **Checkpoints.** `scripts/probe_w18a3_siliquant_e2_e3_full.py` supplies `PATHS, TEST, CAL, definitions, quant, arithmetic, capture`. `scripts/probe_w18a5c_fast_cached.py` lines 119–287 implement selection, replay and diagnostics. Revisions under `Qwen/` are `Qwen2.5-1.5B` at `8faed761d45a263340a0528343f099c05c9a4323` and `Qwen2.5-1.5B-Instruct` at `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. Local configs give 28 layers, width 1536, MLP 8960, tied embeddings, vocabulary 151936 and final RMS epsilon $10^{-6}$. CPU FP32 evaluation of stored weights, eager attention, six threads, one inter-op thread, deterministic algorithms. Weight simulation writes dequantized floats. No packed memory or GPU timing inference.
* **Panels.** `R(m).test_passages` has 12 authored passages, 766 adjacent unpadded next-token pairs, pooled by token. `R(m).calibration_passages` has four disjoint texts. No chat template or special tokens. Let $p$ be that checkpoint's FP32 teacher, $q$ its variant, $y$ the observed token. KL is mean $D_{\rm KL}(p\Vert q)$, NLL is mean $-\log q_y$, PPL is $\exp(\mathrm{NLL})$, ΔNLL is variant minus FP32. Natural logs throughout. Mean norm is $\operatorname{mean}\|z\|_2$ over raw vocabulary logits. Entropy and maximum probability are means of $H(q)$ and $\max_i q_i$. Agreement is the fraction of matching unrestricted teacher and variant top IDs.
* **Arithmetic.** `w14a_results.json → prompts.D, prompts.W, pairs, targets` matches the prompt generator. In each format, 36 positive ordered ADD pairs with sum 2–9 and 35 SUB pairs with $3\le a\le9$, $1\le b<a$. All 71 pairs appear twice, giving 142 scored prompts. The word version has two demonstrations. The digit version ends in a space after the equals sign. The driver checks a one-token answer suffix. Hits count unrestricted final-position top IDs. Margin is mean true logit minus strongest other logit, distinct from the swap contrast. FP32 panel counts in digit ADD, digit SUB, word ADD, word SUB order are (34,35,36,35) and (35,35,36,35). Do not substitute the 32-item filtered SUB panel from §3.
* **Quantizer.** In each contiguous row group of 128 weights let $c=(\max w+\min w)/2$, $r=(\max w-\min w)/2$, $\ell=c-\alpha r$, $u=c+\alpha r$, $K=2^b-1$, $s=\max((u-\ell)/K,10^{-30})$ and $\zeta=-\ell/s$. Apply
  \[
  Q_{b,\alpha}(w)=s\left[\operatorname{clip}_{[0,K]}(\operatorname{round}(w/s+\zeta))-\zeta\right].
  \]
  Real zero point, nearest rounding with ties to even. For Gate/Value use $\alpha=1$. Modify only indicated matrices. Gate = `gate_proj`, Value = `up_proj`. For E2, bpw is nominal code bits across eight equal-size matrices at L24–27 and excludes metadata. `SURG` assigns (G,V) = (4,2) on 24,26 and (2,4) on 25,27. `INV` reverses it. T152/M109 assign the protected Value layers to the wrong schedule.
* **Down projection.** Only L27 `down_proj` changes. One common $\alpha$ for each of 70 contiguous 128-column blocks across all 1536 rows, separate affine scales per row group. **3L** and **2L** are 3 and 2 bits using 0.65 to 1.00 inclusive, step 0.05 (8 choices). **2X** uses 2 bits and 0.35 to 1.00 inclusive, step 0.05 (14 choices). No extended 3-bit result or finer spacing exists. “Extended” is accurate. A finite grid remains constrained. RTN = `RTN_MAX` fixes 1. FROB = `FROB_MSE`, RAW = `RAW_E_GRAM`, GAIN = `GAIN_EGAMMA_GRAM` and ACT = `ACT_EGAMMA_CAL` minimize the four block losses given in §5.3 with the first minimizing grid value selected. PPL and KL are evaluated after assembling all blocks. Neither selects the per-block alphas.
* **Source fields.** Use `D(m).FP32`, `D(m).isolated.ISO_L24_27_{G3_VFP32,GFP32_V3,G2_VFP32,GFP32_V2}`, `D(m).E2.L24_27_*` and `D(m).grids[grid][str(bits)].conditions[rule]`. Columns come from `test_kl_nats, test_nll, test_ppl, arithmetic.correct, arithmetic.mean_margin` and the diagnostic fields `delta_nll, mean_logit_norm, mean_entropy, mean_top1_probability, test_top1_agree`. Floor and mean use `alpha[rule]` at the same grid node. B and I denote Base and Instruct.

### 4.2 Drop-in Markdown and LaTeX tables

Use the definitions in §4.1 as the common table legend. The LaTeX blocks require only existing table packages. Table numbering is automatic.

**Isolated Gate and Value quantization at layers 24–27. The other branch stays at FP32. Hits are out of 142.**

| Model | Branch | KL | NLL | PPL | Hits | Margin |
|---|---|---:|---:|---:|---:|---:|
| B | FP32 | 0.000000 | 3.399017 | 29.934664 | 140 | 2.864609 |
| B | G3 | 0.031137 | 3.421583 | 30.617848 | 139 | 2.918222 |
| B | V3 | 0.026936 | 3.429707 | 30.867584 | 139 | 2.915103 |
| B | G2 | 0.172089 | 3.556758 | 35.049378 | 137 | 2.484095 |
| B | V2 | 0.229086 | 3.578602 | 35.823409 | 140 | 3.015759 |
| I | FP32 | 0.000000 | 3.443505 | 31.296459 | 141 | 4.146789 |
| I | G3 | 0.019622 | 3.447255 | 31.414029 | 141 | 4.193209 |
| I | V3 | 0.032460 | 3.473586 | 32.252205 | 140 | 4.060156 |
| I | G2 | 0.138774 | 3.582680 | 35.969822 | 140 | 3.933708 |
| I | V2 | 0.204798 | 3.608237 | 36.900956 | 140 | 3.860751 |

~~~latex
\begin{table}[tbp]
\centering
\caption{Isolated Gate and Value quantization at layers 24--27. The other branch stays at FP32. Hits are out of 142.}\label{tab:isolated}
\small\setlength{\tabcolsep}{3pt}
\begin{tabular}{@{}llrrrrr@{}}
\toprule
Model & Branch & KL & NLL & PPL & Hits & Margin \\
\midrule
B & FP32 & 0.000000 & 3.399017 & 29.934664 & 140 & 2.864609 \\
B & G3 & 0.031137 & 3.421583 & 30.617848 & 139 & 2.918222 \\
B & V3 & 0.026936 & 3.429707 & 30.867584 & 139 & 2.915103 \\
B & G2 & 0.172089 & 3.556758 & 35.049378 & 137 & 2.484095 \\
B & V2 & 0.229086 & 3.578602 & 35.823409 & 140 & 3.015759 \\
\midrule
I & FP32 & 0.000000 & 3.443505 & 31.296459 & 141 & 4.146789 \\
I & G3 & 0.019622 & 3.447255 & 31.414029 & 141 & 4.193209 \\
I & V3 & 0.032460 & 3.473586 & 32.252205 & 140 & 4.060156 \\
I & G2 & 0.138774 & 3.582680 & 35.969822 & 140 & 3.933708 \\
I & V2 & 0.204798 & 3.608237 & 36.900956 & 140 & 3.860751 \\
\bottomrule
\end{tabular}
\end{table}
~~~

**Gate and Value allocations at layers 24–27. The budget covers the two branches only. Hits are out of 142.**

| Model | bpw | Allocation | KL | NLL | PPL | Hits | Margin |
|---|---:|---|---:|---:|---:|---:|---:|
| B | 3.0 | G3_V3 | 0.045284 | 3.430056 | 30.878379 | 136 | 2.993154 |
| B | 3.0 | G4_V2 | 0.233961 | 3.586599 | 36.111069 | 139 | 3.037679 |
| B | 3.0 | G2_V4 | 0.174501 | 3.562379 | 35.246951 | 130 | 2.494766 |
| B | 3.0 | SURG | 0.218051 | 3.618702 | 37.289140 | 138 | 3.046991 |
| B | 3.0 | INV | 0.191754 | 3.528506 | 34.073022 | 139 | 2.645340 |
| B | 4.0 | G4_V4 | 0.009827 | 3.408971 | 30.234127 | 140 | 2.830869 |
| B | 4.0 | G5_V3 | 0.032065 | 3.433733 | 30.992130 | 139 | 2.919905 |
| B | 4.0 | G3_V5 | 0.021776 | 3.408492 | 30.219628 | 139 | 3.009849 |
| I | 3.0 | G3_V3 | 0.047536 | 3.467976 | 32.071756 | 139 | 4.112687 |
| I | 3.0 | G4_V2 | 0.209909 | 3.615225 | 37.159714 | 139 | 3.882593 |
| I | 3.0 | G2_V4 | 0.141395 | 3.592952 | 36.341184 | 136 | 3.796485 |
| I | 3.0 | SURG | 0.189505 | 3.640705 | 38.118697 | 139 | 3.921842 |
| I | 3.0 | INV | 0.158566 | 3.563416 | 35.283526 | 140 | 3.784483 |
| I | 4.0 | G4_V4 | 0.010085 | 3.457655 | 31.742467 | 140 | 4.012655 |
| I | 4.0 | G5_V3 | 0.041795 | 3.479473 | 32.442629 | 140 | 4.058600 |
| I | 4.0 | G3_V5 | 0.019930 | 3.448417 | 31.450563 | 141 | 4.228727 |

~~~latex
\begin{table}[tbp]
\centering
\caption{Gate and Value allocations at layers 24--27. The budget covers the two branches only. Hits are out of 142.}\label{tab:allocations}
\small\setlength{\tabcolsep}{3pt}
\begin{tabular}{@{}lrlrrrrr@{}}
\toprule
Model & bpw & Allocation & KL & NLL & PPL & Hits & Margin \\
\midrule
B & 3.0 & G3\_V3 & 0.045284 & 3.430056 & 30.878379 & 136 & 2.993154 \\
B & 3.0 & G4\_V2 & 0.233961 & 3.586599 & 36.111069 & 139 & 3.037679 \\
B & 3.0 & G2\_V4 & 0.174501 & 3.562379 & 35.246951 & 130 & 2.494766 \\
B & 3.0 & SURG & 0.218051 & 3.618702 & 37.289140 & 138 & 3.046991 \\
B & 3.0 & INV & 0.191754 & 3.528506 & 34.073022 & 139 & 2.645340 \\
\midrule
B & 4.0 & G4\_V4 & 0.009827 & 3.408971 & 30.234127 & 140 & 2.830869 \\
B & 4.0 & G5\_V3 & 0.032065 & 3.433733 & 30.992130 & 139 & 2.919905 \\
B & 4.0 & G3\_V5 & 0.021776 & 3.408492 & 30.219628 & 139 & 3.009849 \\
\midrule
I & 3.0 & G3\_V3 & 0.047536 & 3.467976 & 32.071756 & 139 & 4.112687 \\
I & 3.0 & G4\_V2 & 0.209909 & 3.615225 & 37.159714 & 139 & 3.882593 \\
I & 3.0 & G2\_V4 & 0.141395 & 3.592952 & 36.341184 & 136 & 3.796485 \\
I & 3.0 & SURG & 0.189505 & 3.640705 & 38.118697 & 139 & 3.921842 \\
I & 3.0 & INV & 0.158566 & 3.563416 & 35.283526 & 140 & 3.784483 \\
\midrule
I & 4.0 & G4\_V4 & 0.010085 & 3.457655 & 31.742467 & 140 & 4.012655 \\
I & 4.0 & G5\_V3 & 0.041795 & 3.479473 & 32.442629 & 140 & 4.058600 \\
I & 4.0 & G3\_V5 & 0.019930 & 3.448417 & 31.450563 & 141 & 4.228727 \\
\bottomrule
\end{tabular}
\end{table}
~~~

**Layer 27 down projection. Floor counts blocks choosing the grid minimum out of 70. Hits are out of 142.**

| Model | Grid | Rule | Mean α | Floor | KL | NLL | PPL | Hits | Margin |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| B | 3L | RTN | 1.000000 | 0 | 0.045774 | 3.403889 | 30.080872 | 139 | 2.975047 |
| B | 3L | FROB | 0.800000 | 0 | 0.033276 | 3.386844 | 29.572466 | 139 | 2.744399 |
| B | 3L | RAW | 0.788571 | 0 | 0.034378 | 3.392076 | 29.727615 | 140 | 2.702408 |
| B | 3L | GAIN | 0.790000 | 0 | 0.037206 | 3.387959 | 29.605466 | 140 | 2.760462 |
| B | 3L | ACT | 0.752857 | 8 | 0.050017 | 3.366580 | 28.979259 | 139 | 2.801638 |
| B | 2L | RTN | 1.000000 | 0 | 0.617648 | 3.792367 | 44.361268 | 116 | 2.191395 |
| B | 2L | FROB | 0.650000 | 70 | 0.152349 | 3.469808 | 32.130571 | 132 | 2.641144 |
| B | 2L | RAW | 0.650000 | 70 | 0.152349 | 3.469808 | 32.130571 | 132 | 2.641144 |
| B | 2L | GAIN | 0.650000 | 70 | 0.152349 | 3.469808 | 32.130571 | 132 | 2.641144 |
| B | 2L | ACT | 0.656429 | 63 | 0.147148 | 3.466899 | 32.037230 | 132 | 2.666602 |
| B | 2X | RTN | 1.000000 | 0 | 0.617648 | 3.792367 | 44.361268 | 116 | 2.191395 |
| B | 2X | FROB | 0.598571 | 0 | 0.126903 | 3.460420 | 31.830354 | 135 | 2.646878 |
| B | 2X | RAW | 0.573571 | 0 | 0.128649 | 3.465768 | 32.001019 | 137 | 2.926930 |
| B | 2X | GAIN | 0.582143 | 0 | 0.139866 | 3.473894 | 32.262143 | 137 | 2.823458 |
| B | 2X | ACT | 0.532143 | 0 | 0.167120 | 3.474131 | 32.269766 | 139 | 3.128315 |
| I | 3L | RTN | 1.000000 | 0 | 0.048614 | 3.446812 | 31.400137 | 140 | 4.158391 |
| I | 3L | FROB | 0.800000 | 0 | 0.035514 | 3.431152 | 30.912228 | 141 | 4.101117 |
| I | 3L | RAW | 0.793571 | 0 | 0.035860 | 3.437261 | 31.101657 | 141 | 3.951898 |
| I | 3L | GAIN | 0.792143 | 0 | 0.038712 | 3.431307 | 30.917029 | 141 | 4.123228 |
| I | 3L | ACT | 0.745714 | 10 | 0.046937 | 3.419032 | 30.539841 | 140 | 4.067071 |
| I | 2L | RTN | 1.000000 | 0 | 0.636181 | 3.842567 | 46.645050 | 133 | 3.096408 |
| I | 2L | FROB | 0.650000 | 70 | 0.149823 | 3.510411 | 33.462025 | 138 | 3.855366 |
| I | 2L | RAW | 0.650000 | 70 | 0.149823 | 3.510411 | 33.462025 | 138 | 3.855366 |
| I | 2L | GAIN | 0.650000 | 70 | 0.149823 | 3.510411 | 33.462025 | 138 | 3.855366 |
| I | 2L | ACT | 0.653571 | 66 | 0.154649 | 3.506457 | 33.329969 | 138 | 3.875586 |
| I | 2X | RTN | 1.000000 | 0 | 0.636181 | 3.842567 | 46.645050 | 133 | 3.096408 |
| I | 2X | FROB | 0.598571 | 0 | 0.139366 | 3.511050 | 33.483421 | 139 | 3.824563 |
| I | 2X | RAW | 0.575714 | 0 | 0.125357 | 3.505959 | 33.313391 | 139 | 3.911861 |
| I | 2X | GAIN | 0.579286 | 0 | 0.147132 | 3.517885 | 33.713066 | 139 | 3.938592 |
| I | 2X | ACT | 0.521429 | 1 | 0.153881 | 3.510092 | 33.451339 | 141 | 4.099474 |

~~~latex
\begin{table}[tbp]
\centering
\caption{Layer 27 down projection. Floor counts blocks choosing the grid minimum out of 70. Hits are out of 142.}\label{tab:down}
\scriptsize\setlength{\tabcolsep}{2.6pt}
\begin{tabular}{@{}lllrrrrrrr@{}}
\toprule
Model & Grid & Rule & $\bar{\alpha}$ & Floor & KL & NLL & PPL & Hits & Margin \\
\midrule
B & 3L & RTN & 1.000000 & 0 & 0.045774 & 3.403889 & 30.080872 & 139 & 2.975047 \\
B & 3L & FROB & 0.800000 & 0 & 0.033276 & 3.386844 & 29.572466 & 139 & 2.744399 \\
B & 3L & RAW & 0.788571 & 0 & 0.034378 & 3.392076 & 29.727615 & 140 & 2.702408 \\
B & 3L & GAIN & 0.790000 & 0 & 0.037206 & 3.387959 & 29.605466 & 140 & 2.760462 \\
B & 3L & ACT & 0.752857 & 8 & 0.050017 & 3.366580 & 28.979259 & 139 & 2.801638 \\
\midrule
B & 2L & RTN & 1.000000 & 0 & 0.617648 & 3.792367 & 44.361268 & 116 & 2.191395 \\
B & 2L & FROB & 0.650000 & 70 & 0.152349 & 3.469808 & 32.130571 & 132 & 2.641144 \\
B & 2L & RAW & 0.650000 & 70 & 0.152349 & 3.469808 & 32.130571 & 132 & 2.641144 \\
B & 2L & GAIN & 0.650000 & 70 & 0.152349 & 3.469808 & 32.130571 & 132 & 2.641144 \\
B & 2L & ACT & 0.656429 & 63 & 0.147148 & 3.466899 & 32.037230 & 132 & 2.666602 \\
\midrule
B & 2X & RTN & 1.000000 & 0 & 0.617648 & 3.792367 & 44.361268 & 116 & 2.191395 \\
B & 2X & FROB & 0.598571 & 0 & 0.126903 & 3.460420 & 31.830354 & 135 & 2.646878 \\
B & 2X & RAW & 0.573571 & 0 & 0.128649 & 3.465768 & 32.001019 & 137 & 2.926930 \\
B & 2X & GAIN & 0.582143 & 0 & 0.139866 & 3.473894 & 32.262143 & 137 & 2.823458 \\
B & 2X & ACT & 0.532143 & 0 & 0.167120 & 3.474131 & 32.269766 & 139 & 3.128315 \\
\midrule
I & 3L & RTN & 1.000000 & 0 & 0.048614 & 3.446812 & 31.400137 & 140 & 4.158391 \\
I & 3L & FROB & 0.800000 & 0 & 0.035514 & 3.431152 & 30.912228 & 141 & 4.101117 \\
I & 3L & RAW & 0.793571 & 0 & 0.035860 & 3.437261 & 31.101657 & 141 & 3.951898 \\
I & 3L & GAIN & 0.792143 & 0 & 0.038712 & 3.431307 & 30.917029 & 141 & 4.123228 \\
I & 3L & ACT & 0.745714 & 10 & 0.046937 & 3.419032 & 30.539841 & 140 & 4.067071 \\
\midrule
I & 2L & RTN & 1.000000 & 0 & 0.636181 & 3.842567 & 46.645050 & 133 & 3.096408 \\
I & 2L & FROB & 0.650000 & 70 & 0.149823 & 3.510411 & 33.462025 & 138 & 3.855366 \\
I & 2L & RAW & 0.650000 & 70 & 0.149823 & 3.510411 & 33.462025 & 138 & 3.855366 \\
I & 2L & GAIN & 0.650000 & 70 & 0.149823 & 3.510411 & 33.462025 & 138 & 3.855366 \\
I & 2L & ACT & 0.653571 & 66 & 0.154649 & 3.506457 & 33.329969 & 138 & 3.875586 \\
\midrule
I & 2X & RTN & 1.000000 & 0 & 0.636181 & 3.842567 & 46.645050 & 133 & 3.096408 \\
I & 2X & FROB & 0.598571 & 0 & 0.139366 & 3.511050 & 33.483421 & 139 & 3.824563 \\
I & 2X & RAW & 0.575714 & 0 & 0.125357 & 3.505959 & 33.313391 & 139 & 3.911861 \\
I & 2X & GAIN & 0.579286 & 0 & 0.147132 & 3.517885 & 33.713066 & 139 & 3.938592 \\
I & 2X & ACT & 0.521429 & 1 & 0.153881 & 3.510092 & 33.451339 & 141 & 4.099474 \\
\bottomrule
\end{tabular}
\end{table}
~~~

**ACT and FP32 on 766 prose positions. Norm is the mean raw logit norm. Agreement compares top tokens against FP32.**

| Model | Grid | KL | ΔNLL | PPL | Norm | Entropy | Max p | Agree |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| B | FP32 | 0.000000 | 0.000000 | 29.934664 | 1420.527613 | 2.811810 | 0.400498 | 1.000000 |
| B | 3L | 0.050017 | -0.032437 | 28.979259 | 1343.057998 | 3.015806 | 0.371758 | 0.852480 |
| B | 2L | 0.147148 | 0.067882 | 32.037230 | 1309.734530 | 3.065850 | 0.366296 | 0.758486 |
| B | 2X | 0.167120 | 0.075114 | 32.269766 | 1221.339280 | 3.079611 | 0.366381 | 0.699739 |
| I | FP32 | 0.000000 | 0.000000 | 31.296459 | 1394.739813 | 2.779618 | 0.403391 | 1.000000 |
| I | 3L | 0.046937 | -0.024473 | 30.539841 | 1305.656941 | 3.015012 | 0.372975 | 0.869452 |
| I | 2L | 0.154649 | 0.062952 | 33.329969 | 1281.505653 | 3.113054 | 0.362185 | 0.729765 |
| I | 2X | 0.153881 | 0.066587 | 33.451339 | 1177.683725 | 3.105116 | 0.365120 | 0.710183 |

~~~latex
\begin{table}[tbp]
\centering
\caption{ACT and FP32 on 766 prose positions. Norm is the mean raw logit norm. Agreement compares top tokens against FP32.}\label{tab:act}
\scriptsize\setlength{\tabcolsep}{2.6pt}
\begin{tabular}{@{}llrrrrrrr@{}}
\toprule
Model & Grid & KL & $\Delta$NLL & PPL & Norm & Entropy & Max $p$ & Agree \\
\midrule
B & FP32 & 0.000000 & 0.000000 & 29.934664 & 1420.527613 & 2.811810 & 0.400498 & 1.000000 \\
B & 3L & 0.050017 & -0.032437 & 28.979259 & 1343.057998 & 3.015806 & 0.371758 & 0.852480 \\
B & 2L & 0.147148 & 0.067882 & 32.037230 & 1309.734530 & 3.065850 & 0.366296 & 0.758486 \\
B & 2X & 0.167120 & 0.075114 & 32.269766 & 1221.339280 & 3.079611 & 0.366381 & 0.699739 \\
\midrule
I & FP32 & 0.000000 & 0.000000 & 31.296459 & 1394.739813 & 2.779618 & 0.403391 & 1.000000 \\
I & 3L & 0.046937 & -0.024473 & 30.539841 & 1305.656941 & 3.015012 & 0.372975 & 0.869452 \\
I & 2L & 0.154649 & 0.062952 & 33.329969 & 1281.505653 & 3.113054 & 0.362185 & 0.729765 \\
I & 2X & 0.153881 & 0.066587 & 33.451339 & 1177.683725 & 3.105116 & 0.365120 & 0.710183 \\
\bottomrule
\end{tabular}
\end{table}
~~~

### 4.3 What the tables decide · T144–158 / M101–115

**Line-by-line reconciliation.** Every displayed historical B KL, PPL and hit count at T144,148,152,156 and M101,105,109,113 matches the corresponding six-place or integer cell above. The 20/70 FROB–GAIN 3-bit selection differences are correct for B, with 23/70 on I. In T156/M113 the 2-bit FROB value refers to **2L only**. The claim that GAIN and ACT are missing has expired. The prior 0.9877 and 0.9758 figures are numerically correct only under the extrapolation below. The corrections to rankings, labels and inference are substantial.

1. **Only B flips the isolated KL ranking with width.** At 3 bits G loses to V on B KL, with both at 139 hits. On I, G wins on KL and by one arithmetic hit. At 2 bits V incurs higher KL than G on both models. B has the opposite ordering on hits (137 G, 140 V) and margins (2.484095 G, 3.015759 V). I ties 140 each and favors G on margin (3.933708 versus 3.860751). All isolated errors are in digit ADD. B at 3 bits also has lower G PPL even though G KL is higher. Use “metric-dependent ranking with partial replication”. An across-model double dissociation is unsupported.
2. **Uniform wins KL.** At 3.0 bpw the increasing KL order is G3_V3, G2_V4, INV, SURG, G4_V2 on both. INV beats SURG by one arithmetic answer on each and by 0.026296 and 0.030939 nats KL respectively. The predicted allocation fails. INV also has **lower mean margin** than SURG on both. G4_V2 versus G3_V3 gains three hits on B and none on I. G2_V4 is worst on hits (130,136). The worst PPL is SURG. At 4.0 bpw the increasing KL order is G4_V4, G3_V5, G5_V3 on both. G3_V5 has the lowest PPL at that budget in both, and one fewer B hit but one more I hit than G4_V4. At both budgets the word panels are perfect throughout E2. Only B G2_V4 also loses a digit SUB answer. Identify the corresponding ceiling effect.
3. **Heuristic audit.** Let $K_G(b),K_V(b)$ denote isolated KL and $K_{ij}$ the paired KL. $K_{42}/(K_G(3)/4+K_V(2))$ equals 0.987719 B, 1.000981 I. $K_{24}/(K_G(2)+K_V(3)/4)$ equals 0.975832 B, 0.962598 I. The implied isolated 4-bit terms are unmeasured. With two measured terms the analogous $K_{33}/(K_G(3)+K_V(3))$ is only 0.779774 B and 0.912717 I. Near-one ratios dominated by the 2-bit term cannot validate additivity. Prefer the measured comparison. The actual paired $K_{42}/K_{33}$ is 5.166492 B and 4.415826 I, versus $K_{24}/K_{33}$ of 3.853456 and 2.974507.
4. **3L.** FROB gives the lowest KL on both, with RAW and GAIN behind it. All three and ACT reduce PPL relative to FP32 on both. ACT gives the lowest PPL of these methods. ACT KL exceeds RTN on B and falls below RTN on I. This is a qualitative divergence even though ACT has the largest KL among the four optimized objectives on both.
5. **2L to 2X.** FROB, RAW and GAIN coincide at 0.65 on all 70 blocks of 2L, yielding identical quantizer inputs and reused metrics. Pairwise counts measure differing alpha choices, without an independent matrix digest. ACT pins 63 B and 66 I blocks. On 2X, different optimized objectives disagree on 17–53 B and 15–54 I blocks per pair. I ACT alone selects the new floor once, at zero-based block 2 (columns 256–383). The best observed KL shifts from ACT on B and the three-way tie on I to **FROB B, RAW I**. Against RTN the latter give 4.8671× and 5.0750× smaller KL. Compare like methods too. FROB KL falls by 0.025446 B and 0.010458 I, while I FROB PPL increases slightly. ACT KL **rises** 0.019972 on B and **falls** 0.000768 on I. Its hits increase from 132 to 139 and 138 to 141. Only I matches its FP32 hit total. The archive does not establish identical correct cases. Every 2-bit down-projection variant has higher PPL than FP32.
6. **Damping diagnosis.** On 3L ACT, mean raw norm changes −5.4536% B and −6.3871% I, entropy +7.2550% and +8.4686%, and mean max probability falls on both. On 2X ACT norm changes −14.0221% and −15.5625%, entropy +9.5242% and +11.7102%, with positive ΔNLL. On I the entropy actually falls slightly between 2L and 2X despite further norm shrinkage. A common logit offset changes the raw norm without changing probabilities. Most decisively, **113/766 B and 100/766 I** prose top IDs change at 3L ACT, computed as $766(1-\text{agreement})$. Positive temperature scaling alone would preserve every argmax. State that the measurements are consistent with average softening plus directional changes. They do not separate these contributions to NLL, establish overconfidence or prove that more shrinkage causes the reversal.

For the exact NLL comparison, write $q=\operatorname{softmax}(z+\delta)$, $p=\operatorname{softmax}(z)$. Then
\[
 -\log q_y+\log p_y
 =\log\sum_i p_i e^{\delta_i}-\delta_y
 =D_{\rm KL}(p\Vert q)+p^\top\delta-\delta_y.
\]
The per-token observed label and the teacher expectation differ. The sample NLL falls when the average excess shift of the observed logit over the teacher-weighted shift exceeds the average KL. This identity explains compatibility. For causal calibration claims, save centered logits, fit a positive temperature on calibration only, evaluate a temperature-only FP32 control and norm-restored ACT on untouched passages, and measure the residual orthogonal to centered FP32 logits. The current paper can report the diagnostic without those new claims.

## 5. Exact mathematical replacements

### 5.1 Winner intervals under a fixed final Value interpolation

T106–119 / M76–84 use $r$ both as divisor and quadratic coefficient, call a nonnegative coefficient positive, conflate normalized hidden states and logits, and use a strict test for every rival despite ties. Even $t/\sqrt{1+t^2}$ is strictly concave on $0<t<1$. The theorem concerns convexity of the winning set. Replace the theorem and proof by this block. The displayed mathematics works in Markdown with theorem/proof headings substituted for the environments.

~~~latex
\begin{theorem}[Winner intervals under final Value interpolation]
Work in exact real arithmetic at one token. Fix the final post-attention
residual $y\in\mathbb R^d$, the live post-SiLU Gate $s$, the clean
and live Value vectors $v_0,v_1$, and the down projection $D$.
Let $h_0=y+D(s\odot v_0)$, $u=D(s\odot(v_1-v_0))$, and
$h(t)=h_0+tu$ for $t\in[0,1]$. The finite-vocabulary readout is
\[
 z(t)=E\Gamma h(t)/\rho(t),\qquad
 \rho(t)=\sqrt{\varepsilon+\|h(t)\|^2/d},\qquad\varepsilon>0,
\]
with fixed diagonal gain $\Gamma$, fixed head $E$, and no
token-dependent output bias or further logit transformation.
Break ties by a fixed total priority order. For any tokens $i,j$,
\[
 z_i(t)-z_j(t)=
 \frac{a_{ij}+b_{ij}t}{\sqrt{q+2ct+kt^2}},
 \quad
 (a_{ij},b_{ij})=(E_i-E_j)\Gamma[h_0\ \ u],
\]
where $E_i$ is row $i$, $q=\varepsilon+\|h_0\|^2/d$,
$c=h_0^\top u/d$, and $k=\|u\|^2/d$.
For each token the set of parameters selecting it is an interval,
possibly empty, a singleton, or all of $[0,1]$, with either
endpoint included or excluded as the comparisons require.
\end{theorem}
\begin{proof}
Linearity of $D$ with $s$ fixed gives the stated residual for
$v(t)=(1-t)v_0+tv_1$. Expanding $\rho^2$ gives the quadratic,
which is at least $\varepsilon$ even if the residual vanishes.
Subtracting head rows gives the numerator. Token $i$ wins exactly
when $a_{ij}+b_{ij}t>0$ for every rival with priority over $i$
and $a_{ij}+b_{ij}t\geq0$ for every lower-priority rival.
Each comparison defines a half-line, the empty set or the whole
line. If $b_{ij}=0$, the constant comparison includes the case
of a permanent tie. Intersect these convex sets with $[0,1]$.
When $u=0$ all logits are constant. Dividing the logits at any
$t$ by a common positive temperature, or adding a common scalar,
preserves every comparison and tie.
\end{proof}
~~~

With zero epsilon separately require $h(t)\ne0$ throughout. A token-dependent post-normalization bias would add $(b_i-b_j)\rho(t)$ to the sign test. Neither a changing Gate nor interpolation upstream of another nonlinear layer is covered. For a fixed pair with strictly reversed endpoint signs the unique tie is $t_*=-a_{ij}/b_{ij}\in(0,1)$. If target wins first and source wins last under fixed priority, their pairwise numerator goes from nonnegative to nonpositive with at least one strict inequality. Thus the unique tie can also be at an endpoint. A third token may preempt the pair before that tie. A target loss to an unspecified rival need not produce a source crossing.

**Endpoint corollary and grid verification.** Let $A,B'$ be the target-win indices at 0 and 1. Let $C_*$ contain swaps losing at both ends to **different** top IDs. A common winner persists by the theorem, including a common non-target winner. Therefore
\[
 A\cap B'\subseteq W(t)\subseteq A\cup B'\cup C_* .
\]
No aggregate monotonicity follows. This proves the bounds from endpoint IDs without new forwards. The predictions in `w17c_peel8_deep_theory/analysis.json → derived[m].controls.last_affine_segment_ideal_bounds.value` agree with recomputation.

| Model | t = 0 | .25 | .50 | .75 | 1 | Shared | Candidates | Pointwise count bound | Interior only |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| B | 63 | 53 | 46 | 38 | 30 | 30 | 9 | [30,72] | none sampled |
| I | 75 | 70 | 67 | 58 | 48 | 48 | 10 | [48,85] | 55 at .50 |

`w18a_results.json → models[m].{grid,top,wins,candidates}`. Recounted the 5×150 grid per model using `w16a_results.json → models[m].basis.word[swaps.target[i]]`. Both endpoint vectors agree elementwise with the frozen and full controls. Zero shared losses, zero sampled win–loss–win sequences, zero interior-only cases outside the sets. B candidates [5,10,35,49,52,59,64,80,121]. I candidates [9,35,46,47,55,64,76,84,126,131]. I row 55, zero-based owner 51, “seven minus two equals”, source five, target three, has IDs [11627,11627,2326,4236,4236], i.e. nine, nine, three, five, five with leading spaces. Its sampled target pattern is 00100. A single positive sample does not give the interval's exact edges or width.

T121/M86 should say **cached five-point readout check**. `scripts/probe_w18a_siliquant_gate_value_braid.py` lines 33–88 builds native states, replays clean and edited suffixes, constructs $h_0,u$ once per case and evaluates five final heads. It saves no intermediate per-token margin table. There is no separate transformer traversal for each interpolation point. The endpoint corollary alone is forward-free. The finite FP32 grid is consistent with the exact theorem and cannot certify every real parameter.

### 5.2 Proposition 1 · Bit-allocation convexity barrier

Use the following after E2. Its assumptions are an explicit model of quantization damage. A high-rate variance law is especially uncertain for two bits, clipping, data-dependent scales and a finite test distribution.

~~~latex
\begin{proposition}[Bit-allocation convexity barrier]
Consider two blocks of $N$ scalar weights each and a fixed code
budget $2Nb$, ignoring scale and offset overhead. Suppose the
errors $e_i$ have mean zero, $\mathbb E[e_1e_2^\top]=0$ and
$\mathbb E[e_i e_i^\top]=C_i 2^{-2b_i}I_N$, with $C_i>0$
independent of the chosen bit widths. Use a fixed local quadratic
loss model with positive semidefinite Hessian $H$, and define
$S_i=C_i\operatorname{tr}(H_{ii})/2$.
If $b-1,b,b+1$ are admissible, moving from $(b,b)$ to $(b+1,b-1)$
improves expected quadratic loss exactly when $S_1>4S_2$.
For $S_1=S_2>0$ the loss ratio is $17/8$.
For $C_1=C_2$ the total error variance ratio is also $17/8$.
\end{proposition}
\begin{proof}
In the model $L(w+e)-L(w)=g^\top e+e^\top H e/2$,
the linear term and the cross-block terms vanish in expectation.
Taking traces leaves $S_1 2^{-2b_1}+S_2 2^{-2b_2}$.
Factoring out $2^{-2b}$, the change is
\[
 \tfrac14 S_1+4S_2-(S_1+S_2)
 =\tfrac34(4S_2-S_1).
\]
This proves the strict inequality and gives equality at $S_1=4S_2$.
For equal positive sensitivities the ratio is
$(2^{-2}+2^2)/2=17/8=2.125$.
For variance alone replace $S_i$ by $NC_i$.
More generally $b_i\mapsto 2^{-2b_i}$ is strictly convex, so
equal positive sensitivities give a unique equal-budget minimum
at the uniform allocation.
\end{proof}
~~~

If $S_2>0$, the criterion is $S_1/S_2>4$. At $S_2=0$ use the inequality itself. If both vanish there is a tie and no ratio. Reverse the labels for the opposite split. A uniform roundoff model with step $\Delta_i=c_i2^{-b_i}$ would give $C_i=c_i^2/12$. The actual step uses $2^b-1$ and data-dependent extrema. Unequal dynamic ranges affect $C_i$. Equal loss sensitivities alone do not imply equal unweighted variances. Bias, correlation and higher-order terms can change the comparison. For a genuinely smooth loss, the stated expectation describes its quadratic surrogate, with a Taylor remainder outside that model. The proposition says nothing about the discontinuous indicator of a correct argmax.

**Reject the inference in the complete receipt and peel Q3.** The measured isolated KL growth for 3→2 bits is 5.526798 and 8.504669 on B Gate and Value, 7.072447 and 6.309307 on I. Mean absolute arithmetic margin-shift growth is 2.349597, 1.491341, 2.282983 and 1.300939 in that order. Ratios of those growth factors (2.352232, 5.702699, 3.097898, 4.849811) compare two metrics. There is no $17/8$ threshold on that quotient. The barrier compares **two allocations under the same loss**. The observed isolated G/V KL ratios at 3 and 2 bits are B 1.155948 and 0.751198, I 0.604498 and 0.677614. They vary with width, so do not identify constant $S_G/S_V$. The measured loss of G4_V2 is consistent with a convex cost of low precision. The study does not identify the cause as a measured 4:1 threshold.

### 5.3 Proposition 2 · Final-layer logit metric and gain-weighted Gram surrogate

A direct substitution of $E\Gamma\Delta W a$ into KL would conflate a numerator perturbation with a normalized logit change and then a vector with a covariance. Use $W=W_{\rm down}^{(L-1)}$, $a=a_{L-1}$, $L=28$, $W\in\mathbb R^{d\times h}$, $a\in\mathbb R^h$, $E\in\mathbb R^{V\times d}$. The following proof separates the exact steps from the calibration proxy.

~~~latex
\begin{proposition}[Final-layer logit metric and gain-weighted Gram form]
Fix the post-attention residual $y$ and the MLP product activation $a$
for each token. Only the last down projection $W$ changes.
Let $x=y+Wa$, $e=\Delta W a$, $A=E\Gamma$,
$\rho(x)=(\varepsilon+x^\top x/d)^{1/2}$ with $\varepsilon>0$,
$z=Ax/\rho(x)$, and $p=\operatorname{softmax}(z)$.
The numerator changes by $\Delta n=Ae$. The actual logits change by
\[
 \delta z=\frac{Ae}{\rho(x+e)}
 +Ax\left(\frac1{\rho(x+e)}-\frac1{\rho(x)}\right).
\]
Set
\[
 J_x=\rho(x)^{-1}I-\frac{xx^\top}{d\rho(x)^3},\qquad
 F_p=\operatorname{diag}(p)-pp^\top .
\]
For a fixed token as $e\to0$,
\[
 D_{\rm KL}\bigl(p\Vert\operatorname{softmax}(z+\delta z)\bigr)
 =\tfrac12 e^\top J_x^\top A^\top F_p A J_x e
   +O(\|e\|^3).
\]
For a fixed perturbation matrix over a finite token population let
$\Sigma_a=\mathbb E[aa^\top]$. The unnormalized squared
logit-numerator error satisfies exactly
\[
 \mathbb E\|\Delta n\|_2^2
 =\operatorname{tr}(\Delta W^\top G_{E\Gamma}\Delta W\Sigma_a),
 \qquad G_{E\Gamma}=A^\top A=\Gamma E^\top E\Gamma .
\]
\end{proposition}
\begin{proof}
Subtract the two normalized readouts. Differentiating $x/\rho(x)$
in direction $e$ gives $J_xe$, so
$\delta z=AJ_xe+O(\|e\|^2)$.
For $\psi(z)=\log\sum_i\exp z_i$, the divergence equals
$\psi(z+\delta z)-\psi(z)-p^\top\delta z$.
The gradient is $p$ and the Hessian is $F_p$. Taylor expansion
cancels the linear term, and substitution gives the claimed remainder
since $\varepsilon>0$ and the vocabulary is finite.
Finally $\|A\Delta W a\|^2=a^\top\Delta W^\top A^\top A\Delta W a$.
Move $aa^\top$ inside the trace and average. The real diagonal
gain is symmetric, giving the stated Gram matrix.
\end{proof}
~~~

**Covariance and factorization.** The activation quantity above is a second moment. With $\mu=\mathbb E a$ the true covariance of the numerator change is
\[
 \operatorname{Cov}(\Delta n)
 =A\Delta W(\Sigma_a-\mu\mu^\top)\Delta W^\top A^\top .
\]
For normalized logits, first-order changes are $A J_x\Delta W a$ and the mean must also be subtracted in computing covariance. In column-major vectorization the averaged KL Hessian is
\[
 \mathbb E\left[aa^\top\otimes
       (J_x^\top A^\top F_p A J_x)\right].
\]
This follows from $e=(a^\top\otimes I_d)\operatorname{vec}(\Delta W)$. The token-dependent metric cannot generally be pulled out. A constant frozen RMS divisor $\rho_0$ and a Euclidean logit penalty give the trace above divided by $\rho_0^2$. Replacing the Fisher by a scalar Euclidean weight is a separate approximation. Even for a uniform teacher $F_p=(I-\mathbf1\mathbf1^\top/V)/V$, which projects away common shifts. An uncentered Gram penalty charges those shifts. Generally $0\preceq F_p\preceq I$ since its quadratic form is a categorical variance. Thus the Euclidean norm bounds the quadratic form for the **same normalized perturbation**. It gives no automatic KL ordering of the numerator proxies.

**Implemented objectives.** For each block $j$ write $B=Q_{b,\alpha}(W_j)-W_j$ and let $A_i$ here denote the scalar calibration mean of $a_i^2$ over all unmasked tokens in the four calibration passages. The driver uses the input embedding Gram. Tied heads justify the same $E$ here. The sign reversal in the code's `original-q` leaves every quadratic unchanged. Use the following aligned block.

~~~latex
\[
\begin{aligned}
 L_{\rm FROB}(B)&=\operatorname{tr}(B^\top B),\\
 L_{\rm RAW}(B)&=\operatorname{tr}(B^\top E^\top E B),\\
 L_{\rm GAIN}(B)&=\operatorname{tr}(B^\top G_{E\Gamma} B),\\
 L_{\rm ACT}(B)&=\operatorname{tr}\!\left(
 B^\top G_{E\Gamma} B\operatorname{diag}(A_i:i\in j)\right).
\end{aligned}
\]
~~~

ACT uses the **squared** activation RMS and drops within-block and across-block off-diagonal terms. Only this diagonal approximation makes the activation-weighted proxy separable over blocks. GAIN assumes an identity second moment. RTN has no minimization. None of these procedures optimizes true test KL, teacher entropy or observed-token NLL. View 2-bit KL results as measurements, far outside any guaranteed small-error regime.

**Clipping tradeoff.** Ignoring the numerical scale floor, reducing $\alpha$ decreases the in-range step $2\alpha r/(2^b-1)$, reducing the high-rate model's in-range rounding variance, approximately step squared over 12. The squared saturation error beyond the interval is $(|w-c|-\alpha r)_+^2$ per clipped weight. The midpoint need not be zero. For random errors $e$ and fixed positive semidefinite metric $M$ the exact identity
$\mathbb E[e^\top M e]=\operatorname{tr}(M\operatorname{Cov}e)+(\mathbb E e)^\top M(\mathbb E e)$
follows by centering. Deterministic clipping can introduce systematic error and cross-coordinate dependence. It need not shrink every logit norm. In fact $\|z+\delta z\|^2-\|z\|^2=2z^\top\delta z+\|\delta z\|^2$ has no forced sign. Cite the observed mean norm shifts separately.

**Other identities at T174/M130.** For $f(g,v)=s(g)v$ the scalar preactivation Hessian is
$\left(\begin{smallmatrix}vs''(g)&s'(g)\\s'(g)&0\end{smallmatrix}\right)$.
Thus $f_{vv}=0$, $f_{gv}=s'(g)$ and $\det H_f=-s'(g)^2\le0$, including equality when $s'(g)=0$. For SiLU, $s''(g)=\sigma(g)(1-\sigma(g))(2-g\tanh(g/2))$. Its sign varies. At one neuron this yields neither a sign theorem after projection nor a necessary gate mechanism in the network.

## 6. Citation audit · all 26 existing keys and local additions

I checked `references.bib` field by field, `CITATION_AUDIT_W18P1.md`, the citation calls and M146–171. The key sets agree (26 BibTeX keys, 26 cited in T, 26 listed and cited in M). Key coverage is not bibliographic verification. All evidence here is local. Source labels **P** = `../portals/ml_wave_dec20/`, **L** = `../portals/lxe/`, **S** = `../` (scratch), **CS** = `w17b_arxiv_2610_25464/`. Git identifiers are snapshot prefixes, checked against local HEAD and origin. A repository date identifies the snapshot, not necessarily first publication. Prefer upstream citation blocks and displayed bylines over inferred real names.

### 6.1 Reconciliation and retention decisions

The order matches the Stage 1 bibliography and M146–171. “Move” means keep only in a separate source inventory if coverage is required. Drop the corresponding generic sentence and citation from the main article. Apply fixes even to retained supplemental entries.

| # | Key | Verified evidence, exact correction and use |
|---|---|---|
| 1 | `chainsearch2026` | CS `metadata.xml`, `abs_v2.html` and `paper_v2.txt`. Title, all eight authors in order, 2610.25464, 2026 and v2 pass. Pin `https://arxiv.org/abs/2610.25464v2`. Protect {ChainSearch}. Keep as an external comparator only. |
| 2 | `muat2026` | P `muat_repo/readme.md`, lowercase, and git 1899482. Maximus Powers and owner URL supported. Replace the constructed question-title with **Weight-Space Learning for Interpretability**. Keep only for activation signatures if the fingerprint section remains. |
| 3 | `platonicmanifold2026` | P `platonic_manifold.html` has the displayed byline **Michael Sharpe**, Project 89, December 2026, v1.1.0. Use `author={Sharpe, Michael}`, `title={The Platonic Manifold}`, `note={Project 89, Coherence Lattice, v1.1.0}`. Canonical URL passes. The page studies geometry with oscillators. Remove the activation-fingerprinting attribution. |
| 4 | `weirdsilicon2026` | P `weird_silicon_repo/README.md` b6f665f. Title and subtitle supported. Use `author={{alesha-pro}}`, preserving the handle. “Alesha Pro” is unsupported. URL passes. Move. |
| 5 | `fern2026` | P `fern_repo/README.md` 4319934, lines 201–209 supply Xu, Jiajun, the given title and 2026. URL passes for the repository. Protect {FERN}. Describe the particular clock cues FERN removes if retained. Move. |
| 6 | `jepa_prh2026` | P `abs_2610.39302.html` and `txt_2610.39302.txt` §2.1. Balestriero and LeCun, title, 2026, 2610.39302 v1 and URL pass. State the shared-positives and model assumptions for agreement up to rotation. Remove the unconditional proof claim. |
| 7 | `dynamicdict2026` | P `abs_2612.15100.html`. Both author strings, title, year, 2612.15100 v1 and URL match. Move. Dictionary complexity cannot validate the experimental protocol. |
| 8 | `localindexes2026` | P `p1_abs.html`, `p1.txt`. Kuffo, van Noort and Boncz, title, 2612.21906 v1, year and URL pass. Move. |
| 9 | `platonicrep2024` | P `p2_abs.html` v5 and `p2.txt` lines 58–59. Huh, Cheung, Wang and Isola, title, arXiv 2405.07987 and ICML 2024 pass. Add `series={Proceedings of Machine Learning Research}, volume={235}`. Keep for representation comparison and protect the title capitalization. |
| 10 | `topoinv2025` | P `p3_abs.html` and `p3.txt`. Four authors, including metadata form `Ziyin, Liu`, title, year and 2510.02670 v1 pass. Move. |
| 11 | `reinforcek2026` | P `p4_abs.html`, `p4.txt` Theorem 1, `p4_ax.txt` and `p4_ax.html`. Title, ten ordered authors, year and 2612.27713 v1 pass. If retained use `https://www.alphaxiv.org/abs/2612.27713` for the secondary link and one bibliography record. The bounded importance-ratio result does not establish a quantization variance law. Move. |
| 12 | `inkling2minibase2026` | S `portal_inkling2_mini_base/page.html`. Thinking Machines Lab, title, canonical URL, 11 December 2026, looped mixture-of-experts description pass. Protect {Inkling 2 Mini Base}. Move. |
| 13 | `tinkerbench2026` | P `tinkerbench_repo/README.md` ecfd46f, explicit citation lines 65–70. Corporate author, title and year pass. Use `https://thinkingmachines.ai/news/tinkerbench` as printed. Move. |
| 14 | `modelspecializer2026` | S `portal_model_specializer/raw/blog_full.html` line 4263. Use `author={Bui, Peggy and Gao, Andy}`, title **Beyond the bottleneck: Rapid AI prototyping with Model Specializer**, Google Research as site, 18 December 2026. Add trailing slash to the existing URL for the canonical form. Move. |
| 15 | `rattle2026` | S `portal_rattle/repo/README.md` 3237c14. Title **Rattle**, a programming language and verification project. Use `author={{anthropics}}` for the software repository. Sujay Jayakar is a commit author. The purported joint paper credit and subtitle lack support. URL passes. Move. |
| 16 | `cops2026` | P `cops_repo/README.md` 34836e7. Replace “A Lean Declaration Reader” with **cops (Compact Operations)**. Shell commands for code, Git and tests. Use `author={{1337isnot1337}}` and the existing URL. Remove the false Lean description. Move. |
| 17 | `pretrainindex2026` | P `pretrain_index_repo/README.md` 1bfbbec. Heading **pretrain-index**. Use `author={{Sudhendra}}`. The index description belongs in a note. URL passes. Move. |
| 18 | `lxe_inference_opt2026` | P `inference_optimization_repo/README.md` 1ea87ed. Heading **Inference Techniques**, `author={{lxe}}` and existing URL. Keep as a catalog if referring to the specific quant-calibration material below. |
| 19 | `lxe_mgx2026` | L `mgx/README.md` 60410b4. Heading **mgx**. FQ4, CUDA and Metal are supported implementation descriptors. Use `author={{lxe}}` and existing URL. Move unless discussing kernel implementation limits. |
| 20 | `lxe_ferrite2026` | L `ferrite/README.md` 6b761b9. Heading **Ferrite**. A Rust operating system kernel with Linux ABI compatibility. URL and owner pass. Remove from low-precision kernel support and move. |
| 21 | `moddednanogpt2026` | `modded_nanogpt_repo/README.md` 4ea6b93, lines 439–446. Upstream gives **2024**, nine names/handles and a different title. Replace with the block below and rename the key in both formats. Speedrun context only. |
| 22 | `primeintellect2026` | `/tmp/w13d_portal.html` title/H1 **NanoGPT Speedrun Frontier**, Prime Intellect, canonical URL as given. The 2026 snapshot/footer supports a snapshot date. `REPORT_W13D_PRIME_INTELLECT_SPEEDRUN.md` distinguishes optimizer step count under fixed architecture from time-to-target. Move. |
| 23 | `galileispecs2026` | S `portal_galilei_specs/raw_portal.html`. HTML title and URL pass, published 16 December 2026. Galilei Labs is a site credit. Protect {Rocq4All}, {Lean} and {Rocq}. Move. |
| 24 | `giexclude2026` | S `portal_gi_exclude/portal_index.html` lines 17–19, 95, 154–159 explicitly credit **Xuda Ye, Deming Chu and Zhihan Zhang**. Two authors missing. Title, URL and 2026 pass. Fix below and move. |
| 25 | `matmulschemes2026` | `w15b_portals/repo.json` and `matmul-explicit-schemes/NOTICE` in that folder. The owner is `aviv-stack`. Use `author={{aviv-stack}}`, `title={{matmul-explicit-schemes}}` and keep the description in a note. No personal byline “Aviv Stack” established. URL and 2026 snapshot pass. Move. |
| 26 | `interp_companion2026` | S `pr_stage_w18d_interp/docs/paper/index.html`. Title, Ahraz Arifuddin, Moissanite Labs and December 2026 pass. Prefer `@techreport` with `institution={Moissanite Labs}` over a fictive journal field. The staged page contains an obsolete canonical path. Use the renamed repository below. Keep only if the paper actually uses an operator from it. |

**Own links.** `RENAME_EXECUTION_LOG_W18R2.json → github.renames[0,6].post_rename.state.full_name` independently supports `https://github.com/Moissanite-Labs/interp` and `https://github.com/Moissanite-Labs/quant`. The current bibliography and M171 already use the first. There is no own quant link in the draft. Add it only for a corresponding artifact and verify its public path before claiming availability. Do not copy the prior slug from the staged companion page. No live URL check was performed.

### 6.2 Exact additions and the evidence they support

**Add qfnx and q4x near calibration, plus the Qwen family source and GPTQ context.** The code record in L `qfnx/quant/quantize_qfnx.py` lines 10–17 takes only names containing `.mlp.experts.`. For a matched layer index ≥24 **and** suffix `down_proj` it sets `k2=10`, otherwise 8 within that branch. Lines 42 and 50 convert this to $K=k2/2$, and `quant/qfn_io.py` lines 11–13 use $n k\,k2/16+2(n+k)$ bytes. Thus nominal 5 versus 4 trellis code bits per weight, not 10 versus 8 bpw. The README's broad down-projection description misses the index condition. This is a prior engineering choice for Qwen3.8-Flash-Next experts with T16 Hadamard-128. It corroborates the relevance of testing late down precision, with **no** independent isolation of the L27 effect, same-model replication, or evidence of the benefit of that promotion alone.

L `q4x/quant/quantize_trellis.py` lines 416–442 search multipliers (1.00, 0.94, 0.88, 0.82) on max-absolute scales rounded via FP16, squared error, signed codes −8 to 7, then column error feedback. This is a precedent for group clipping with different quantizer geometry. It is not the study's affine 2-bit protocol. The software entries below use repository handles as corporate names, titles as displayed and fixed snapshot identifiers. Both repositories have 2026 notices. Use the URL printing instructions in §8.

~~~bibtex
@misc{lxe_qfnx2026,
  author = {{lxe}},
  title  = {{qfnx}},
  year   = {2026},
  url    = {https://github.com/lxe/qfnx},
  note   = {Software, revision 9fdac81974b89a1cef5835ad36b4503e70e96eb9}
}

@misc{lxe_q4x2026,
  author = {{lxe}},
  title  = {{q4x}},
  year   = {2026},
  url    = {https://github.com/lxe/q4x},
  note   = {Software, revision 607d18b0060dc4b52d44493d9d4a6422d86bf1e7}
}

@misc{qwen25family2024,
  author = {{Qwen Team}},
  title  = {{Qwen2.5}: A Party of Foundation Models},
  month  = sep,
  year   = {2024},
  url    = {https://qwenlm.github.io/blog/qwen2.5/}
}

@article{frantar2022gptq,
  author  = {Frantar, Elias and Ashkboos, Saleh and Hoefler, Torsten and Alistarh, Dan},
  title   = {{GPTQ}: Accurate Post-Training Quantization for Generative Pre-trained Transformers},
  journal = {arXiv preprint arXiv:2210.17323},
  year    = {2022},
  url     = {https://arxiv.org/abs/2210.17323}
}
~~~

For Qwen use the local `Qwen2.5-1.5B-Instruct` revision pinned in §4.1, `README.md` Citation section. For GPTQ, local bibliographic evidence is secondary and concordant. L `dsx/quant/README.md` lines 94–95 gives surnames, title and ID. P `inference_optimization_repo/sources/arxiv.org.md` lines 89–94 gives title, URL and 2022 date. Its `techniques/quant-calibration/batched-cuda-gptq-many-experts.md` lines 44–52 gives full ordered names. Use the preprint metadata only. No original GPTQ paper replication or venue claim. For a calibration-specific catalog citation, use the existing corrected key 18 and its `techniques/quant-calibration/per-expert-gptq-routing-weighted-down-hessian.md`, which distinguishes the routed down input from the shared gate/up input.

**Add Epoch only alongside a retained time-to-target comparison.** Local `/tmp/opencode/epoch_nanogpt.html` contains this recommended citation, canonical URL and CSV link. `/tmp/opencode/epoch_nanogpt.csv` has 92 data rows, SHA-256 `41579eab5ab3ab00dd561c3287faa8bc73a01234f054f7e2a395e3db64ee49ae`. This is processed Modded-NanoGPT data, not independent experimental confirmation or evidence of CPU acceleration. The optional HyperQwen source is the **lxe fork**, L `HyperQwen/drafter/gptq_utils.py` lines 21–55, default group 128, symmetric GPTQ, optional 11-point 0.75–1.00 MSE search. Cite it only if discussing that specific comparator. Other sibling engines and the search playbook add no direct circuit evidence.

~~~bibtex
@misc{EpochAiImpactsNanogptSpeedrunRecordTime2026,
  title  = {{AI impacts observatory: NanoGPT speedrun record training time}},
  author = {{Epoch AI}},
  year   = {2026},
  month  = {10},
  url    = {https://epoch.ai/data/nanogpt-speedrun-record-time},
  note   = {Data from modded-nanogpt (Keller Jordan) (https://github.com/KellerJordan/modded-nanogpt), processed by Epoch AI. Accessed: 20 Dec 2026}
}

@misc{lxe_hyperqwen2026,
  author = {{lxe}},
  title  = {{HyperQwen}},
  year   = {2026},
  url    = {https://github.com/lxe/HyperQwen},
  note   = {Software fork, revision 07443a8d869705ddfe8651829d90eb19ba849350}
}
~~~

**Replacement records for keys 21 and 24** if kept. Use these in place of the two earlier records. The first preserves upstream author order and spelling, with braces for handles. The second adds the local canonical URL to the supplied entry.

~~~bibtex
@misc{modded_nanogpt_2024,
  author = {Keller Jordan and Jeremy Bernstein and Brendan Rappazzo and
            {@fernbear.bsky.social} and Boza Vlado and You Jiacheng and
            Franz Cesista and Braden Koszarsky and {@Grad62304977}},
  title  = {{modded-nanogpt}: Speedrunning the {NanoGPT} baseline},
  year   = {2024},
  url    = {https://github.com/KellerJordan/modded-nanogpt}
}

@misc{YeChuZhang2026,
  author = {Ye, Xuda and Chu, Deming and Zhang, Zhihan},
  title  = {Graph Isomorphism with an Excluded Topological Minor},
  year   = {2026},
  note   = {Manuscript, 18 December 2026},
  url    = {https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/}
}
~~~

Use a numeric bibliography or format visible Markdown keys as code. Remove reliance on unrelated verification papers as authority for the method. The supplied portal set alone is insufficient for priority claims about activation patching, representation alignment, SwiGLU, RMSNorm or mixed-precision optimization. Cite original works only with verified metadata. Omit first-discovery and comprehensive-survey claims in this version.

## 7. Four production figures

Use the campaign root from §2 as the common base for every path. Read values as stored, round labels only. Use vector PDF for TeX and SVG or a high-resolution PNG for Markdown, shared scales across B/I facets, labeled units, embedded fonts, color-blind-safe colors and redundant shape cues. Use letters and distinct markers for B and I. Preserve zeros and coincident observations with labels or aligned rows. No smoothing, independent error bars from replay or significance stars. The following captions are insertable verbatim.

### fig_01 · Activation interventions and winner intervals

* Sources are `w16a_results.json → models[m].controls[k].word_sub` and `w18a_results.json → models[m].{grid,wins,top,candidates}`. Check `models[m].basis.word` and `models[m].swaps.target` in the former for each ID comparison. Use `w17c_peel8_deep_theory/analysis.json → derived[m].controls.last_affine_segment_ideal_bounds.value.{min_wins,max_wins}` for the ideal envelopes.
* Left, paired dots for full edit, `freeze_gate_26_full`, `freeze_mlp_26_full`, `freeze_value_27_full`, `freeze_mlp_27_full`. Horizontal axis target wins /150 from 0 to 90. B = (30,2,1,63,63), I = (48,5,3,75,78). This shows opposite effects of freezing the penultimate MLP and final Value.
* Right, x = $t$ (0, .25, .5, .75, 1), y = wins /150 on the same scale. Plot the §5.1 points, fine connecting guides and labeled brackets for [30,72] and [48,85]. Beneath, a five-tile strip for I index 55 with top words nine, nine, **three**, five, five. Mark target three only at $t=.5$. Avoid an interpolated switching boundary.
* **Caption.** “With the same steering edit, freezing MLP26 reduces target wins and freezing final Value increases them. All shared endpoint wins persist on the five-point grid. One Instruct case selects the target only at the sampled midpoint. The interval theorem constrains individual winners and permits this pattern.”

### fig_02 · Precision allocations versus the conditional frontier

* Source `w18a5c_results_complete.json`, `D(m).isolated` and `D(m).E2` using the full keys mapped in §4. For the eight E2 keys strip only the prefix `L24_27_` and map `SURG_G4_24_26_V4_25_27` to SURG and `INV_V4_24_26_G4_25_27` to INV.
* Use two model rows with matching categorical y positions grouped as G3, V3, G2, V2, then 3.0 bpw and 4.0 bpw in §4 order. Two aligned x scales, prose `test_kl_nats` (0–0.25, lower better) and misses $142-\texttt{arithmetic.correct}$ (0–12, lower better). Highlight uniform, ring INV and SURG, label the B 5 versus 2 and I 2 versus 2 isolated 2-bit misses. Add a short annotation that the 3-bit isolated KL ranking differs across checkpoints. Keep distinct budgets separated.
* In a separate **theory** panel use log-base-2 horizontal $r=S_G/S_V$ from 1/16 to 16. Plot split/uniform quadratic damage vertically, $(r/4+4)/(r+1)$ for G+1 and $(4r+1/4)/(r+1)$ for V+1. Draw $y=1$, crossings at 4 and 1/4 and the common 2.125 at 1. This analytic inset is the only generated curve here. No empirical point represents a measured sensitivity ratio.
* **Caption.** “Uniform allocation minimizes measured prose KL at 3 and 4 nominal bits per weight in both checkpoints. The inverse schedule beats the proposed schedule on KL and hit count. The Base arithmetic preference for isolated 2-bit Value becomes a tie on Instruct. The inset shows the separate quadratic error model and its one-bit transfer threshold.”

### fig_03 · The clipping floor and the measured 2-bit outcomes

* Source `w18a5c_results_complete.json → D(m).grids[g]["2"]` for `g=legacy,extended`. Use `grid`, `alpha[rule]`, `mean_alpha[rule]`, `difference_count` and `conditions[rule].test_kl_nats` with the five exact rule names in §4. No losses or held-out scores indexed by a common fixed alpha are present.
* Left panels, B above I, x = 0.35, 0.40, …, 1.00. Draw empirical cumulative selection curves $N_g(x)=\sum_{j=0}^{69}\mathbf1[\alpha_{g,j}\le x]$ from 0 to 70 for each rule, faceting legacy versus extended and shading the excluded legacy range. Alternatively use the same bins as a five-row count heatmap with exact bin counts for coincident curves. Label the three coincident 70/70 jumps at 0.65 and RTN's fixed jump at 1.00. Mark I ACT's one block at 0.35 and report mean selections. Preserve the rightmost 1.00 bin.
* Right, paired legacy/extended KL dots by rule, log x from 0.1 to 0.7 nats. Label the 2X minima 0.126903 B FROB and 0.125357 I RAW. Label ACT's opposite KL shifts. Use distinct markers for grid and model. Each dot is one assembled matrix. Avoid presenting a mean selected scale as one global optimum.
* **Caption.** “At 2 bits three objectives select the legacy minimum in all 70 blocks of each checkpoint. Extending the grid separates their selections. Frobenius error gives the lowest observed extended-grid KL on Base and the raw embedding Gram gives the lowest on Instruct. Curves count selected block scales. Dots report the held-out KL of assembled matrices.”
* If a literal KL-versus-common-alpha response is later required, it needs additional scored matrices with a single fixed scale applied to every block at each grid point. The five selection rules choose among candidates and do not create five different matrices when the same alpha is forced. The current figure is fully supported without that new experiment.

### fig_04 · Entropy, norm and the PPL–KL tradeoff

* Source `w18a5c_results_complete.json → D(m).FP32` and `D(m).grids[g][b].conditions[rule]` for (legacy,3), (legacy,2), (extended,2) with bit keys as strings. Use all five rules as context. Deduplicate identical vectors per bit and checkpoint while retaining multi-label legends for RTN and the legacy three-way tie.
* Make two B/I columns. Upper panels plot `test_kl_nats` on x (linear with zero included) and `test_ppl` on y with each FP32 horizontal line. Add a labeled zoom for KL 0–0.18 to keep RTN extremes visible without crowding the clipped points. Lower panels plot percentage change in `mean_logit_norm` on x versus percentage change in `mean_entropy` on y, both relative to that model's FP32. Use one common point ID across both views. Use a shape for 3L, 2L, 2X, a star for FP32, saturated color for ACT and muted context for other rules. Annotate ACT 3L and 2X with ΔNLL and top-ID disagreements. Use open versus filled markers for positive versus negative ΔNLL. Do not join conditions into a causal path.
* **Caption.** “At 3 bits activation-weighted clipping lowers sample perplexity while moving both checkpoints away from their FP32 distributions. Lower mean logit norm and higher entropy accompany the change. At 2 bits both ACT variants exceed FP32 perplexity. Changed top tokens exclude an exact positive temperature rescaling.”

## 8. Publication plan and sign-off checks

**Title decision.** T15–17/M1 stacks a coined phrase and two subtitles and suggests generality beyond one family. Recommended title for Stage 3 is **“When a Value Brake Fails to Predict Bit Allocation in Qwen2.5”**. Here “fails” refers to the tested protection schedule. If the editor wants an entirely descriptive title, use **“Late SwiGLU Interventions and Low-Bit Allocation in Qwen2.5”**. Keep **Ahraz Arifuddin** and **Moissanite Labs**, December 2026. No author or affiliation substitution. This review supplies corrections and insertion blocks, leaving continuous prose to Stage 3.

**Abstract and order.** Begin with the testable question of whether activation interventions predict precision allocation. Give the two 1.5B checkpoints and 25 owners × six alternate answers. State the 33 and 27 returns, the winner-interval theorem under an explicit fixed readout, then the failed allocation and the two different extended-grid KL winners. State the small prose and arithmetic panels and the partial arithmetic replication. Drop the literature tour, ambiguous slash counts and unsupported mechanism chain. Place fingerprinting, exploratory cross-depth controls and exact Countdown enumeration in appendices if retained. Suggested main sequence is question and directly relevant literature → checkpoints, interventions and readouts → directional controls → four corners and final Value → winner intervals and grid → quantizer and conditional theory → failed allocation, clipping and diagnostics → limitations. Keep the steering controls distinct from the interpolation test and the clean quantization evaluation. Rebuild cross-references with labels.

| Status | Permissible scope |
|---|---|
| Exact under explicit assumptions | Winner intervals and their count bounds, product and Hessian identities, the finite enumeration, the quadratic allocation comparison, normalized differential and separate numerator trace identity. |
| Observed intervention contrasts | Changes of top IDs, margins and distributions after specified clean replacements, finite deletions and simulated weight changes on the specified checkpoints and panels. No attribution to unique neurons or a single natural route. |
| Descriptive or external | Cross-checkpoint geometry, sensitivity proxies, degree of softening, ChainSearch AUROC and engineering precedents. |
| Unresolved | New data, other seeds and training lineages, other 0.5B variants, 7B–70B+ transfer, non-Qwen circuits, non-SwiGLU networks, learned sparse policies, calibrated generalization, packed costs and GPU fused-kernel throughput. |

**Statistical discipline.** Three deterministic replays do not increase sample size. Do not treat 150 swaps as independent prompts, 142 queries as independent mathematical problems or 766 positions as independent documents. Give raw counts, denominators and full panels. No paired significance claim for quantization can be recovered from only marginal hit totals and pooled KL. For later inference retain per-query correctness, per-passage loss sums and lengths, and per-case endpoint gaps. Pair resampling by owner for steering, operand/problem across formats for arithmetic and passage for prose, recomputing the pooled ratio and PPL within each resample. Use an untouched evaluation set after method choice. Avoid treating the observed minimum among several methods as an unbiased future advantage. Reuse of the same panels across successive analyses warrants exploratory language.

**External hygiene.** Scanning T through T182 and M through M142 finds **five** internal marker occurrences in each format, including the introductory marker for four list items. The zero-ID check currently fails. I found zero other listed campaign families, zero `/home/` strings, zero obsolete own repo links and zero drafting model or CLI self-mentions in the scientific bodies. Scientific checkpoint names are necessary. After the deletions, rescan the body, captions, tables, generated labels, metadata and PDF text. Keep any AI attribution only in the requested AlphaXiv metadata. Do not insert the internal audit, artifact paths, execution flags or reviewer identities into the results.

**Bibliography and rendering.** T184–187 nests the generated bibliography in an empty manual one. Delete both manual environment lines. One workable replacement using the existing BibTeX flow is

~~~latex
\bibliographystyle{plain}
\bibliography{references}
~~~

Standard `plain` does not reliably print `url` fields. With that choice put a single `\url{...}` in `howpublished` for software and in `note` for papers as needed, preserving other notes. Alternatively use a URL-aware style and keep the supplied `url` fields. Protect proper nouns and initialisms with braces. Do not add a second manual QED symbol. For Markdown render each citation as a real linked reference or use a citation processor. Plain bracketed keys alone are unresolved. Use one bibliography as source of truth and check rendered URLs and author lists.

**Exit sequence for Stage 3.**

1. Resolve C1–C6 before polishing. Import the four table pairs from §4, theorem and two propositions from §5, and the vetted records in §6. Preserve named priorities and the negative findings in the abstract, figures and conclusion.
2. Resolve M1–M8 including the graph specifications, correcting V16-derived claims in both formats. Keep the original study panels separate. No new inference is needed for the bounded claims here.
3. Resolve N1–N3. Compare both outputs with §4 after rendering, remove all pending language, scan for internal strings and unresolved citations, then run the full TeX/BibTeX build and inspect page breaks, table widths and figures. Keep public data manifests separate from this editorial memo.

The corrected evidence package is ready for Stage 3 integration. Submission remains conditional on applying these changes and inspecting the rendered manuscript.

**Review validation.** I compared 64 Markdown data rows (570 cells, including repeated diagnostic rows) with their LaTeX counterparts and checked the numbers and labels against the complete JSON. The 40 earlier four-corner cells also passed at the draft precision in both files. Pandoc parsed the four replacement tables, theorem/proposition environments and eight BibTeX records. This checks structure only. No TeX engine was available on the active path for PDF layout verification. The source hashes of all four Stage 1 files were unchanged at sign-off.

