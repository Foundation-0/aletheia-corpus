# SOP-25 Expectation-Mismatch Inversion x SOP-27 Recursive Why-Peel: GPU Strike 11 (Observer Medium Deconvolution, Real Silicon)

**Audited package:** `deliverable/` (blinded 7-gate audit: PASS, 0 R1 / 0 R2 / 1 R3; see `AUDIT_FLASH_GPU_STRIKE11_VERDICT.md`). All numbers below were independently recomputed from raw `results/` artifacts during the audit (zero numerical discrepancies vs `RESULTS.md`, `README.md`, `results/summary.json`, and the companion receipt).
**Hardware:** one uncontrolled laptop GPU board (RTX 3080 Laptop, SM 86, 8 GiB), board-only NVML power, serial stages. CPU-only audit; the GPU was not touched during peeling.
**Sieve legend (as applied in prior SOP-27 peels):** T1 = prototype/implementation defects (fixable in code or training); T2 = fundamental mathematical/information-theoretic obstructions (survive any implementation fix); T3 = hardware/execution-environment walls; T4 = actionable decisions and preregistered falsifiable predictions.

## 0. The Three Expectation Mismatches (Inversion Summary)

| Exp | Local proxy moved FORWARD | Preregistered objective moved BACKWARD | Verdict |
|---|---|---|---|
| 1 (Dory-2.0-4B v4 rank8 projection repair) | local MSE `0.26227 -> 0.16104` (**-38.6%**); KL won **8/8** windows vs raw | raw PPL `20.5425 -> 20.6078` (rose); raw NLL **+0.003178 nats/token**; total KL moved only **-0.81%** | FAIL (-raw_effect, -raw_joint, -consistency, -gain_joint, -orth_joint, -scramble_joint, -shuffle_joint, -dark_joint) |
| 2 (Qwen2.5-0.5B symmetric 4-bit KV-Value pilot) | corruption tiny (raw KL `0.00050`); iso pooled-gain ratio `0.99974` ~ no-op | pilot transfer ratio **1.00357** (> 1 = worse than doing nothing; required <= 0.95); KL **rose 2.57%** | FAIL (-transfer, -both_heads, -kl_effect, -raw_effect, all joint gates) |
| 3 (3-seed pointer LM conditional stopping) | B beat A overall by **+27.5 / +29.5 / +31.9 pp**; hop-2 mastered 100% by B/C | **B hard accuracy 3.23% / 3.53% / 2.66%** (= chance `1/32 = 3.125%`) on all arms incl. B; innovation never beat margin | FAIL on all 3 seeds (-need, -margin, -budget, -iso/-perm/-small/-scramble) |

The inversion pattern is identical in all three: a cheap local proxy (Euclidean MSE, tiny KL, overall accuracy) improved while the true decision variable (label NLL, transfer error, hard-query accuracy) regressed or sat at chance. The peel below isolates why each proxy was structurally incapable of tracking its objective.

---

## 1. Exp 1 Inversion Peel: -38.6% Local MSE and 8/8 KL Window Wins, yet +0.00318 NLL and Rising Raw PPL

**Observed decomposition (recomputed from raw artifacts):** rank8 minus raw, nats per target over all 2,048 test targets: dKL = **-0.000425**, dLabel = **+0.003602**, dNLL = **+0.003178** (identity dNLL = dKL + dLabel holds exactly). Tail (21 highest-reference-loss targets): dKL = -4.78e-05, dLabel = +0.000281. Bulk (2,027 targets): dKL = -0.000377, dLabel = +0.003321 - the bulk, not the tail, drives the loss increase. Local MSE ladder: raw `0.26227` -> dark (mean residual only) `0.20367` -> rank8 `0.16104`; shuffle (signed offset null) `0.32445`.

### Layer 1 (Why did MSE fall 38.6% but total KL move only 0.81%?)
Because the fitting objective and the decision objective live in different geometries. The rank-8 map is a centred ridge regression (penalty 1% of mean diagonal) on 4,096 positions minimizing **Euclidean** error in projection space. Euclidean error weights directions by their variance; teacher KL weights directions by their **Fisher information** in logit space. The measured ladder proves most of the Euclidean error mass sits in directions the teacher barely reads: removing the mean residual alone (dark) captures `0.26227 -> 0.20367` (58% of the total rank8 MSE reduction) yet moves KL by only `0.0524651 -> 0.0523628` (-0.20%). **T2 (fundamental):** an L2-optimal linear repair is not KL-optimal; the two objectives agree only when the error covariance is isotropic in Fisher metric, which quantization error is not.

### Layer 2 (Why is dLabel positive - the correction moves probability AWAY from observed labels?)
Why-peel: dKL < 0 on 8/8 windows means the repaired projection is on average closer to the teacher's output distribution. dLabel > 0 means that, per token, probability mass shifted away from the token that actually occurred. Both can hold simultaneously only if the correction reduces divergence in high-probability regions while misallocating mass on the specific realized labels - i.e., the fit absorbs **average** structure (which generalizes across windows, hence 8/8 KL wins) but perturbs **per-token** label geometry (hence NLL up). The changed-greedy counts `[55, 0, 10, 0, 0, 0, 0]` confirm the perturbation is concentrated in a few rounds, not uniform. **T1 component:** the ridge penalty (1% of mean diagonal) and BF16 deployment rounding of factors/offset add per-token noise the validation-window average cannot see. **T2 component:** any map that reduces average KL by rotating mass between near-tied candidates will sometimes cross a label boundary; with Top-1 agreement already at 87.6%, the remaining 12.4% of positions are exactly where label flips cost NLL.

### Layer 3 (Why can't a bigger or better single-layer fit fix this? The 1/52 ceiling)
The repair targets exactly one tensor: `layers.51.mixer.down_proj` - the last down projection of a 52-layer stack. The fitting target is the **reference product on the same compressed input**: the fit learns what the reference would have output *given the already-corrupted input*. Information destroyed by quantization in layers 1-51 is unrecoverable at layer 51 (data-processing inequality). **T2 (fundamental):** single-layer repair has a hard information ceiling of roughly 1/52 of the total error structure, and upstream errors are **correlated** with the layer-51 input, so the rank-8 factors partially fit that correlation - which is why the fit generalizes across windows (KL wins) while injecting label-adverse bias (dLabel up). Prediction 1 and 4 below test this directly.

### Layer 4 (Why did raw PPL rise when fitted PPL (19.98) is far below raw PPL (20.54)? The temperature-calibration gap)
Each arm fits its own inverse temperature by 22 validation bisections on [0.25, 4]; fitted temperatures: raw `1.11676`, rank8 `1.11904`. The raw-vs-fitted PPL gap within one arm (`20.54` vs `19.98`, a 2.8% scale effect) is larger than the entire between-arm KL effect (0.81%). This exposes a hidden assumption in the experiment design: a large fraction of the measurable "error" is **global scale miscalibration**, which a rank-8 linear map cannot repair without also disturbing label geometry - and per-arm temperature refitting partially masks scale effects while leaving the label term exposed. **T1 (design):** the preregistered gate demanded raw-PPL improvement (`raw_effect >= 1e-4` nats) from a repair whose dominant recoverable error mode is scalar, not directional.

### Sieve verdict for Exp 1
- **T1:** single-layer repair target; Euclidean fitting loss mismatched to the KL decision metric; per-arm temperature refit confound; BF16 factor rounding.
- **T2:** L2-vs-Fisher geometry mismatch; data-processing ceiling on single-layer repair of upstream corruption; average-KL vs per-token-label tension.
- **T3:** none found - timed windows passed at ~100 Hz sampling; hardware does not explain the failure.
- **T4:** predictions 1-4 below.

---

## 2. Exp 2 Inversion Peel: Transfer = 1.0036 on Symmetric 4-bit KV Values

**Observed (recomputed):** raw KL `0.00049974` (corruption is tiny); pilot KL `0.00051258` (KL **rose** 2.57%); transfer error ratios vs the static-mean baseline: pilot **1.00357** (Head1 1.00563, Head2 1.00160), orth (permuted gains) 1.01221, scramble (shuffled targets) 1.00502, iso (pooled gain) **0.99974**. Required: pilot <= 0.95, strictly below every control, and < 1 on each head. Probe bias `0.01841`, fitted pilot gain `0.40464`.

### Layer 1 (Why does the online disjoint-prefix guide-star correction fail?)
The corruption is **per-token symmetric rounding with a row-adaptive step**: step = max(row max-abs, 1e-6)/7, codes -7..7, applied to the first 192 value rows of the final attention layer only. Symmetric rounding around zero with a step that scales to each row's own maximum produces rounding error that is, to first order, **zero-mean and near-independent across positions** - white noise, not systematic bias. The pilot estimates the *mean* rounding error from 32 disjoint prefix positions (stride 6) and applies a per-coordinate gain to all 192 rows. When the true bias is ~0, the optimal correction is ~0, and any fitted nonzero gain **adds variance on unseen rows**: measured pilot ratio 1.0036 > 1. The iso control (one pooled gain, shrunk toward zero) lands at 0.99974 - statistically indistinguishable from "do nothing" - which is exactly what white noise predicts.

### Layer 2 (Why do the controls behave the way they do?)
orth (permuted gains) is the **worst** at 1.01221: permutation destroys whatever weak coordinate alignment the 32-sample fit captured, so the fitted gains are not pure noise - they carry a small amount of pilot-specific structure that does not transfer. scramble (shuffled fitting targets, matched norm) at 1.00502 sits between pilot and orth. The ordering pilot < scramble < orth is the signature of **overfitting a 32-sample estimate with a 10%-of-variance ridge**: the fit memorizes pilot-position idiosyncrasies (stride-6 aliasing is a candidate T1 mechanism) rather than estimating a transferable bias.

### Layer 3 (Connection to inverse-theory boundaries: white-noise vs systematic-channel regimes)
The package's own README states the governing principle: "Repeating a deterministic rounding adds no new observation," and for a linear map H with additive noise of covariance S, minimax error falls as 1/n only for functionals in the range of H-transpose; outside it, worst-case error is unbounded. Symmetric per-token adaptive-step rounding sits at the **white-noise boundary**: the "guide stars" observe the same deterministic rounding function at different positions, so they carry no information about other positions' errors beyond the (near-zero) mean - the 1/n rate has nothing to average into. Calibration transfers only in the **systematic-channel distortion regime**: asymmetric (zero-point) rounding, outlier clipping, or fixed per-channel scales create a bias that is constant across positions and therefore estimable from a prefix and transferable to unseen rows. Exp 2 tested the white-noise regime and confirmed the boundary empirically: near-zero systematic bias (KL = 0.00050) implies near-zero transferable correction (best ratio 0.99974 ~ 1). **T2 (fundamental):** no pilot estimator can beat the static mean when the channel bias is zero; the required <= 0.95 gate was unreachable in this regime by construction.

### Sieve verdict for Exp 2
- **T1:** 32-sample pilot with stride 6 (possible position aliasing); ridge at 10% of mean pilot variance overfits; per-coordinate gains where a pooled shrinkage is indicated.
- **T2:** white-noise boundary of deterministic symmetric rounding - zero transferable bias; inverse-theory 1/n rate inapplicable outside range(H-transpose).
- **T3:** none - note the experiment measures no cache-traffic saving (storage stays BF16), so no hardware claim was at stake.
- **T4:** predictions 5-7 below.

---

## 3. Exp 3 Inversion Peel: B Hard Accuracy 2.7-3.5% Across All 3 Seeds

**Observed (recomputed):** hard queries = hops > 2 (712 / 765 / 713 per seed). Hard accuracy is **identical across all nine arms** on each seed: 3.23% / 3.53% / 2.66% vs chance 1/32 = 3.125%. Hop breakdown (seed 11 shown; 22/33 analogous): hop1 656/656 (100%) all arms; hop2 A = 117/680 (17%) vs B/C/margin/innovation = 680/680 (100%); hop3 = 9/366 (2.5%) and hop4 = 14/346 (4.0%) for **every** arm, with **exactly 1 distinct predicted class** on hops 3 and 4. `clean_hard_zero_fraction = 1.0` on all seeds. Innovation early exits on hard queries: seed 11: **0/712**, seed 22: **765/765**, seed 33: **0/713** - bimodal degenerate behavior. Validation thresholds for innovation: -0.0313 / -2.5734 / -0.0421 (unstable scale across seeds). The fit itself looked healthy on validation (innovation risk fit: before 2.53 -> after 0.44 on seed 11).

### Layer 1 (Why is B hard accuracy at chance when B overall accuracy is 66%?)
Because the trained prototype is **not depth-essential on hard queries**. B (four dedicated passes) perfectly masters 1-2 hop queries but collapses to a single constant prediction on 3-4 hop queries - the extra passes add nothing there (B hard = A hard = everyone hard = chance). The preregistered gate assumed depth-essentiality: "B must exceed A by >= 25 pp on hard queries." That assumption is a **training-premise hypothesis, not a property of the stopping rule**. The measured 0 pp hard gap falsifies the premise "this prototype model needs depth for hard queries," not the hypothesis "conditional innovation stopping helps when depth is needed."

### Layer 2 (Why did the prototype fail to become depth-essential? T1 root causes)
1. **Degenerate clean-check feature:** the clean embedding at a pointer is zero, so the clean check contributes an identically zero update (`clean_hard_zero_fraction = 1.0`). The risk rule's input feature is degenerate by construction.
2. **Deliberate leakage shortcut:** each frozen predictor receives row one divided by 32 in row zero - a leak that lets 1-2 hop queries be solved without iterative depth, so training never had to develop multi-hop circuits.
3. **Training distribution:** 400 batches x 64 histories drawn from fixed generator offsets (1000/41000/42000/43000 + seed) apparently under-represents 3-4 hop chains, so hop-3/4 behavior never left the single-class collapse.
4. **Validation/dispatch mismatch:** validation used batches of 64, dispatch used single histories - the package itself notes the saved records cannot isolate a numerical-threshold effect from a sample change.

### Layer 3 (Why did innovation behave bimodally - 0/712 vs 765/765 hard exits?)
The innovation rule estimates the squared difference from late logits using the first two passes plus a residual-variance estimate in four bins, and never reads the late answer. On this prototype, early states are **flat** on hard queries: all arms produce one distinct predicted class on hops 3-4, i.e., early passes cannot distinguish candidate answers at all. A risk statistic computed from uninformative early states is noise; a threshold fit to noise on validation either never fires (seeds 11/33) or always fires (seed 22, where innovation NLL 2.2985 was far worse than margin 1.7901). The unstable validation thresholds (-0.031 vs -2.573 vs -0.042) confirm the statistic has no stable scale. **Delayed-hop trap:** queries whose answer only becomes determinate at the final hop are invisible to any early-exit rule. **Flat-prefix trap:** prefixes where early states are equal across different late answers make early exiting fundamentally unsafe. Both traps are present at ~100% rate on hard queries in this prototype.

### Layer 4 (Why this is NOT a falsification of conditional innovation stopping - the depth-essentiality gap)
The decisive comparison: a **non-depth-essential model** (this prototype: B hard = 3%, extra passes worthless on hard queries) versus a **genuinely depth-essential model** (B hard ~ 100%, A hard low, late passes actually resolve hard queries). Conditional stopping can only be tested in the second regime: there, exiting early on easy queries saves work while continuing on hard queries preserves accuracy. In the first regime every policy degenerates to the same constant predictor on hard queries, so all stopping rules look equally bad and the experiment measures the prototype's training failure, not the stopping rule's quality. The package frames this honestly (all gates marked FAIL, hop table published), but the scientific reading must be: **Exp 3 is a T1 prototype/training-premise failure that never reached the T2 question.**

### Sieve verdict for Exp 3
- **T1 (dominant):** zero clean-check feature; leakage shortcut removing depth pressure; training distribution under-covering 3-4 hop chains; validation/dispatch batch mismatch; unstable risk-statistic scale.
- **T2 (conditional, not yet tested):** if a repaired model still exhibits flat early states on a large fraction of hard queries, no early-exit rule reading only early states can be safe on those queries (identifiability limit) - but the *fraction* of such queries is an empirical quantity this experiment never measured cleanly.
- **T3:** none - all 81 timed windows per seed passed sampling checks.
- **T4:** predictions 8-10 below.

---

## 4. T4: Preregistered Falsifiable Predictions for Follow-Up Silicon Experiments

**Exp 1 (projection repair):**
1. **Multi-layer dose-response:** fit rank-8 repairs at k = 1, 4, 13, 52 layers. Prediction: total KL reduction grows ~ k/52 while dLabel stays positive; if KL reduction saturates well before k = 52, the Euclidean-vs-Fisher mismatch (not layer count) is the binding constraint. Falsifies the 1/52-ceiling explanation if k = 52 still yields dLabel > 0 with dKL ~ 0.
2. **Fisher-weighted refit:** refit the same rank-8 factors minimizing validation KL (or Fisher-weighted MSE) instead of Euclidean MSE. Prediction: dLabel shrinks below |dKL| while local MSE reduction drops below 38.6%. If dLabel stays at +0.0036 under KL-optimal fitting, the label-term rise is not an artifact of the L2 objective (would upgrade the geometry mismatch from T1 to T2).
3. **Shared-temperature control:** freeze one temperature across all arms. Prediction: the raw-vs-fitted PPL gap (20.54 vs 19.98) collapses and the rank8 raw-PPL rise shrinks substantially. Persistence would refute the scale-miscalibration account.
4. **Clean-input repair:** fit the same rank-8 map on BF16 reference (uncorrupted) inputs. Prediction: dLabel <= 0 on clean inputs. dLabel > 0 even on clean inputs would prove the repair map is label-adverse independent of upstream corruption.

**Exp 2 (KV-Value pilot):**
5. **Regime crossover:** repeat the pilot under (a) asymmetric zero-point rounding, (b) outlier-clipped rounding, (c) fixed per-channel scales with nonzero mean bias. Prediction: pilot transfer ratio drops <= 0.95 in at least one systematic regime while staying ~1.00 under symmetric adaptive-step rounding. If pilot also fails under fixed per-channel scales with measured nonzero bias, the pilot estimator (T1), not the regime (T2), is at fault.
6. **Bias decay law:** measure per-coordinate mean rounding error directly and increase pilot positions 32 -> 64 -> 128. Prediction: |estimated bias| decays ~ 1/sqrt(n) and the fitted gain shrinks toward 0; transfer ratio approaches 1.000 from above. Non-decaying gain implies position aliasing (stride-6 structure).
7. **Stride randomization:** randomize pilot positions instead of stride 6. Prediction: transfer ratio unchanged (~1.00) under white noise; a significant change indicts the deterministic stride (T1).

**Exp 3 (conditional stopping):**
8. **Depth-essentiality precondition gate:** before any stopping-rule test, require B hard accuracy >= 90% with A hard <= 50% (curriculum training on 3-4 hop chains; remove the row-0 leakage; nonzero learned clean probe). Prediction: in that regime innovation beats margin on NLL at >= 1.25x speed. If no training regime achieves B hard > 90% while A hard < 50%, the task family itself is non-depth-essential (T2) and must be redesigned around delayed-hop traps.
9. **Flat-prefix census:** construct queries where early passes give identical logits across candidate answers but the late pass disambiguates; measure their fraction. Prediction: early-exit rules fail exactly on that fraction; innovation stopping is viable only if the fraction is small AND detectable from residual variance. A large undetectable fraction would be a genuine T2 falsification of early exiting for this model class.
10. **Risk-statistic stability:** after repairing the clean-check feature, refit thresholds per seed. Prediction: validation thresholds stabilize in scale across seeds and hard-query exit rates become intermediate (neither 0/712 nor 765/765). Continued bimodality would indicate the risk statistic itself (not the prototype) is degenerate.

---

## 5. Cross-Experiment Meta-Peel (Why did all three proxies decouple from their objectives?)

Layer 1: each experiment optimized or screened on a **surrogate geometry** (Euclidean projection error, tiny average KL, overall accuracy) while the preregistered decision lived in a **different geometry** (per-token label NLL, transfer error on unseen rows, hard-query accuracy).
Layer 2: the surrogates were chosen because they are cheap and locally measurable; the objectives are expensive and global. The decoupling is therefore not bad luck but a predictable consequence of proxy choice.
Layer 3: in each case the package's own theory section predicted the decoupling (L2-vs-Fisher mismatch; "repeating a deterministic rounding adds no new observation"; "equal early states can lead to different late answers") - the experiments confirmed the theory's boundary conditions rather than refuting the proposals' core claims.
Layer 4 (T4 decision): the correct follow-up investment is not "try harder" on the same proxies but the regime-crossover and precondition-gated experiments in Section 4, each with an explicit falsification path. None of the three failures, as measured, falsifies the underlying proposals (multi-layer Fisher-geometry repair; systematic-regime calibration; conditional stopping on depth-essential models); all three falsify specific **proxy-to-objective bridge assumptions**, which is the actionable content of this peel.
