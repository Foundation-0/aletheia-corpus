# COUNCIL_LPI69_EU_VIBE — Adversarial Falsification & Experimental Design Blueprint

**Experiment:** `EXP-TUBEGUARD-1` — Macroscopic Wilkinson Tube Unification
**Council role:** Adversarial Falsification & Experimental Methodology Specialist (EU node, Vibe)
**Models under test (live off-host GPU):**
- `SiliGoedel-V3.2` — 27B Qwen3.5 dense hybrid formal prover (Claims 1, 2, A1–A2, NVFP4 A3)
- `Qwen/Qwen4-35B-A3B` — 40-layer, 256-expert, top-8 MoE (Claims 4, 5, B1–B3)
**Budget:** hard cap **$10.00 total cloud spend** across all runs.
**Data discipline:** `cal_train_128.jsonl` is calibration-only. Evaluation uses **only** `test_ppl_96.jsonl` and `test_eval_80.jsonl`, which are strictly disjoint from calibration. No test item may influence any calibration statistic, threshold, or per-layer parameter.

**Purpose of this document:** this is the pre-registration. Every threshold, sample size, seed, and kill gate below is fixed *before* any GPU run. The explicit goal is to try to **falsify** every unification claim, and to make circular validation, data leakage, post-hoc threshold tuning, and weak baselines structurally impossible rather than merely discouraged.

---

## 1. Adversarial Attack on Every Claim — 5 Ways `EXP-TUBEGUARD-1` Could Be a Mirage

Each subsection states the claim, then the concrete mechanism by which it could be an artifact, then the control that detects it.

### Attack Claim 1 — `PC-WSC`: exact per-layer `a_l*` vs fixed `a = 0.15`

**Claim:** per-layer optimal step sizes `a_l*` (estimated from sampled Hessians) beat a single fixed `a = 0.15`.

**Falsification mechanisms:**

1. **Hessian sample-size rank deficiency.** If the Hessian `H_l` for layer `l` is estimated from `N` sampled activation outer products with `N < d` (layer hidden dimension), `H_l` is rank-deficient (rank ≤ N). A Cholesky factorization then either fails or — worse — succeeds on a regularized `H_l + εI` that encodes the ridge, not the curvature. The resulting `a_l*` is then a function of the ridge and the sample noise, not of the true curvature. **Detection:** record `rank(H_l)`, condition number `κ(H_l)`, and Cholesky success per layer; kill any layer where `rank(H_l) < d` or `κ > 1e8` from the per-layer comparison and report it separately.
2. **Non-Gaussian outlier activations.** If activations contain heavy-tailed outliers (common in formal-prover checkpoints with rare token bursts), the empirical Hessian is dominated by a handful of samples. `a_l*` then overfits to those outliers and generalizes worse than the robust fixed `a = 0.15`. **Detection:** report per-layer kurtosis of sampled activations; stratify the held-out NLL comparison by activation-kurtosis bucket.
3. **Downstream error amplification mismatch.** The per-layer loss `tr((W−W̃) H_l (W−W̃)^T)` is a *local* quantity; what matters is end-to-end NLL. If downstream layers amplify errors non-uniformly, the layer-optimal `a_l*` under local weighting can be globally suboptimal (error amplification weighting mismatch between the local Hessian metric and the true downstream Jacobian). **Detection:** the primary gate is held-out NLL, not reconstruction error; reconstruction error is reported only as a diagnostic. Also include the **layer-permuted `a_l*` null**: randomly permute the per-layer values across layers. If permuted `a_l*` matches true `a_l*`, the per-layer structure carries no information.

### Attack Claim 2 — Logit-Margin `TubeGuard` vs Random & Entropy

**Claim:** ranking tokens by raw logit margin `Δ_logit = z_(1) − z_(2)` and escalating the top-k% to FP16 recovers more argmax flips than Random or entropy baselines.

**Falsification mechanisms:**

1. **Entropy / max-prob may match or beat raw margin.** For softmax logits, `H(p)` and `1 − p_(1)` are monotone-ish functions of the full distribution, not just the top-2 gap. In heavy-tailed logit distributions (typical of a 27B prover with a sharp argmax), the margin `z_(1)−z_(2)` can be large even when the *rest* of the distribution is diffuse, or small when the top-2 are close but the tail is peaked. Entropy captures tail uncertainty that margin ignores. It is entirely plausible that `tilde_entropy` ≥ `tilde_margin` in flip-recovery. **Design consequence:** entropy is a first-class baseline, not a strawman; the kill gate requires beating Random, and the claim of margin superiority requires beating entropy under the pre-registered McNemar test, not by eyeball.
2. **The oracle-leakage bug (critical).** Comparing **quantized** `tilde_Δ_logit` (observable at inference from the quantized model's logits) against **ground-truth FP16** `Δ_logit` is a classic leakage bug: the FP16 margin is an oracle that is *not observable at inference time*. A `TubeGuard` policy that uses FP16 `Δ_logit` to select tokens is not deployable; any win it shows is an upper bound that cannot be realized. Worse, if the FP16 margin is used *anywhere* in the selection pipeline (even to break ties), the reported inference-time recovery rate is contaminated. **Hard rule (pre-registered):** all scoring in Test A2/B3 uses `tilde_Δ` computed **from the quantized model's own logits only — zero oracle peeking**. The FP16 margin may be computed post-hoc purely as a diagnostic of "how much headroom the oracle would have had," and must never enter the selection. Receipts must attest that the escalation mask was computed from quantized-logit statistics only.
3. **Selection-bias circularity.** If the budget `k` or the score normalization (e.g. `tilde_margin / rho_hat`, where `rho_hat` is estimated token-difficulty) is tuned on the test set, the recovery rate is post-hoc. **Rule:** `k ∈ {1%, 2%, 5%, 10%, 20%}` is swept, but the headline kill gate is fixed at a single pre-registered point (below), and all other `k` are reported as a curve, not cherry-picked.

### Attack Claim 3 — `NVFP4` Block-16 Mean-Centered `FWHT` vs un-centered `FWHT`

**Claim:** mean-centering each block-16 before the Walsh–Hadamard transform (`FWHT`) improves NVFP4 (E2M1) quantization over un-centered `FWHT`.

**Falsification mechanisms:**

1. **Zero-mean inputs make centering a no-op.** LayerNorm outputs are approximately zero-mean by construction. For any block whose empirical mean `μ_b ≈ 0`, mean-centering changes nothing except spending bits to store `μ_b`. **Detection:** report the distribution of `|μ_b|` across blocks; stratify the gain by `|μ_b|` decile. If gains concentrate only in high-`|μ_b|` blocks, the claim is conditional, not universal, and must be stated as such.
2. **DC bit overhead.** Storing the per-block mean costs bits (or a side channel). If the mean is stored at FP16 per block-16, that is 16 extra bits per 16 weights = 1 bit/weight overhead on top of 4 bits/weight — a 25% effective bit-rate increase that must be charged honestly against the E2M1 payload. **Rule:** Test A3 compares *end-to-end effective bpw including DC overhead*, and also reports the "free-DC" variant (mean folded into a shared scale) so the reader can see both.
3. **Transform-domain energy compaction may already handle the DC.** FWHT puts the DC component in coefficient 0; E2M1 quantization of a large DC coefficient is cheap in relative terms. If blocks are near-zero-mean, un-centered FWHT may lose almost nothing. **Detection:** report per-coefficient energy concentration (Gini coefficient of FWHT coefficient magnitudes) for centered vs un-centered; if the top-1 coefficient already holds >95% of energy in both cases, centering cannot help and the claim is falsified a priori on those blocks.

### Attack Claim 4 — `Qwen4-35B-A3B` MoE Router Top-k Cliff & O(1) Jump Shock

**Claim:** tokens whose router top-8 expert set flips under quantization show an O(1) jump in output error.

**Falsification mechanisms (confounding):**

1. **Norm confounding.** Flipped tokens may simply be higher-`||h||_2` tokens: larger-norm hidden states produce larger absolute L2 errors for the same relative perturbation, and may also be more prone to router flips. Then `||ỹ − y||_2` on flipped tokens is large because `||h||_2` is large, not because the flip is catastrophic. **Control:** report **norm-normalized relative jump** `||ỹ − y||_2 / ||y||_2` (and `/ ||h||_2`), and stratify flipped vs invariant tokens by input-norm quantile. The claim survives only if flipped tokens show elevated *relative* error within the same norm stratum.
2. **Layer-depth confounding.** Deeper layers have larger Lipschitz constants; a flip at layer 35 is mechanically more damaging than at layer 5. **Control:** stratify by layer index (40 strata) or layer bucket (early/mid/late); compare flipped vs invariant within stratum. Report Top-8 Jaccard and flip rate per layer.
3. **Selection on the outcome.** Defining "flip" via the quantized router and "error" via the same quantized forward pass can correlate by construction. **Control:** router ground truth from the FP16 router (diagnostic only), and the jump measured on downstream hidden states, with the norm-matched control above.

### Attack Claim 5 — Upstream Drift / False-Safe Failure Mode

**Claim (implicit in any TubeGuard deployment):** if the quantized margin `tilde_Δ_logit` is not in the escalated set, the token is "safe."

**Falsification mechanism — the false-safe blindspot:** a large fraction of argmax flips can occur on tokens whose *quantized* margin is in the **top 50%** (i.e., look confident under the quantized model) even though the FP16 argmax differs. If the quantization itself shifts the logits, the quantized margin ranks tokens by the wrong confidence. **Pre-registered diagnostic (mandatory):** compute the exact fraction of argmax flips whose `tilde_Δ_logit` falls in the top 50% of all tokens in that sequence. If this fraction is high (e.g. > 20%), the false-safe mode is real and any "TubeGuard leaves 90% of tokens alone safely" claim is falsified. Report the flip fraction as a function of `tilde_Δ` decile — the full curve, not one number.

---

## 2. Exact Falsifiable Kill Gates & Matched Null Matrix

Global conventions: seeds `{0, 1, 2, 3, 4}` (5 seeds everywhere unless stated); all rates reported with Wilson 95% CIs; all paired comparisons via exact McNemar; family-wise correction via Holm-Bonferroni across the pre-registered primary tests listed in §3. PASS requires all sub-criteria; PARTIAL = primary numeric gate met but a matched null or robustness criterion fails; FALSIFIED = primary gate missed.

### Test A1 — `SiliGoedel-V3.2` Hessian & per-layer `a_l*`

**Setup.** Calibration Hessians from `cal_train_128.jsonl` only. For each layer `l`: sample `N_l ≥ 4d` activation vectors (target; record actual `N_l`), form `H_l = (1/N_l) Σ x x^T`, symmetrize, attempt Cholesky `H_l = L L^T`.

- **Cholesky stability gate:** layer passes only if Cholesky succeeds without added ridge beyond `ε = 1e-6 · tr(H_l)/d`, `rank(H_l) = d`, `κ(H_l) < 1e8`. Failing layers are excluded from the per-layer claim and reported.
- **Primary metric:** held-out NLL on `test_ppl_96.jsonl` (strictly disjoint from calibration) for: per-layer `a_l*`, fixed `a ∈ {0.0, 0.01, 0.15}`, and **layer-permuted `a_l*` null** (5 permutations, seed 0–4).
- **Diagnostic metric:** weighted reconstruction error `E_l = tr((W − W̃) H_l (W − W̃)^T)` summed over layers.
- **Kill gate:** `NLL(a_l*)` must beat `NLL(a=0.15)` by ≥ 0.5 nats/token on `test_ppl_96.jsonl` (paired across the 5 seeds, Holm-corrected), AND beat the layer-permuted null by the same margin. Otherwise FALSIFIED (or PARTIAL if it beats fixed-a but not the permutation null — meaning the values matter but not their layer assignment).

### Test A2 — `SiliGoedel-V3.2` `TubeGuard` (strict inference-observable)

**Scoring (quantized model only, zero oracle peeking).** For every generated token position, from the **quantized** model's logits compute: `tilde_margin = z̃_(1) − z̃_(2)`, `tilde_margin / rho_hat` (rho_hat = pre-registered per-position difficulty estimate from calibration only), `tilde_entropy = H(p̃)`. Baselines: 5-seed Random.

**Protocol.** Budgets `k ∈ {1%, 2%, 5%, 10%, 20%}` of tokens per sequence escalated to FP16 (rest quantized). Eval on `test_eval_80.jsonl`. Metrics per (score, k, seed):
- **flip-recovery rate** = fraction of FP16-vs-quantized argmax flips whose position was escalated;
- **full-token exact argmax match rate** (quantized+escalation vs FP16 argmax);
- **NLL recovery** = fraction of FP16 NLL gap closed;
- **AUROC and AUPRC** of each score for predicting flips.

**Kill gate (pre-registered headline):** at escalation budget `k ≤ 10%`, `TubeGuard(tilde_margin)` must achieve **≥ 25 percentage points** flip-recovery over Random-10% (5-seed mean, Wilson CI lower bound must still satisfy the gap after Holm-Bonferroni). If margin does not beat `tilde_entropy` under exact McNemar on discordant pairs, the margin-specific claim is FALSIFIED even if TubeGuard-as-a-concept passes. PARTIAL if recovery gate passes but AUROC < 0.75 or entropy matches margin.

### Test A3 — `NVFP4` Block-16 `Φ_16` + Mean-Centered FWHT (SiliGoedel-V3.2 weights)

Three arms, all block-16 E2M1 NVFP4:
1. **Naive E2M1** (per-block FP8 scale, no transform);
2. **Un-centered FWHT + E2M1**;
3. **Mean-Centered FWHT + E2M1**, with DC mean stored per block and its bit overhead charged (report effective bpw = 4 + 16/16 = 5 bpw for arm 3; also report free-DC variant).

Metrics: per-layer and total weighted reconstruction `tr((W−W̃)H(W−W̃)^T)` (H from Test A1), plus held-out NLL on `test_ppl_96.jsonl` for each arm. Stratify by `|μ_b|` decile and by FWHT energy-Gini. **Kill gate:** MC-FWHT must beat both Naive and Un-centered by ≥ 2% relative reconstruction-error reduction at equal or lower effective bpw, on ≥ 70% of layers, and must not lose on held-out NLL (paired, 5 seeds). If gains appear only in top `|μ_b|` decile, verdict is PARTIAL (conditional claim) and the document must state the condition.

### Tests B1–B3 — `Qwen4-35B-A3B` MoE Router Cliff & Router-`TubeGuard`

**Arms (all 40 MoE layers):** (a) weights + router quantized NVFP4; (b) weights quantized, router FP16; (c) weights quantized, router quantized + MC-FWHT block-16. Eval on `test_eval_80.jsonl`, 5 seeds.

- **B1 — Cliff characterization.** Per layer: Top-8 **Jaccard** between FP16 and quantized router expert sets, flip rate. Per token: norm-normalized relative L2 jump `||ỹ − y||_2 / ||y||_2` on router-flipped vs router-invariant tokens, **stratified by layer bucket (layers 1–13 / 14–27 / 28–40) and by input-norm `||h||_2` tercile**. Kill gate for the O(1) jump-shock claim: median relative jump on flipped tokens must exceed invariant tokens by ≥ 2× within every (layer-bucket × norm-tercile) stratum where flip rate ≥ 1%; Mann-Whitney U + stratified permutation test, Holm-corrected. If the effect vanishes within strata, the cliff is confounding — FALSIFIED.
- **B2 — Inference-observable router scoring.** AUROC of `tilde_Δ_router` (quantized router margin, quantized model only) and of router entropy for predicting expert-set flips. Report AUROC with DeLong 95% CI. Gate: AUROC ≥ 0.80 for the cliff to be *predictable at inference*; below that, Router-TubeGuard is unjustified.
- **B3 — Router-`TubeGuard`.** Escalate positions with top `≤ 5%` `tilde_Δ_router` to FP16 router. Compare vs 5-seed Random-5% null. Metrics: expert-set flip-recovery rate, argmax match rate, NLL recovery, AUROC/AUPRC. Kill gate: ≥ 25 pp recovery over Random-5% with Wilson lower bound intact after Holm-Bonferroni; McNemar vs router-entropy baseline required for margin-specific claim.

---

## 3. Exact Statistical Inference Protocol (Zero P-Hacking)

1. **Paired argmax comparisons — exact McNemar.** For TubeGuard vs Entropy (A2) and MC-FWHT vs Naive/Un-centered (A3, B): build the 2×2 discordance table over token positions (both correct / only A correct / only B correct / both wrong vs FP16 argmax). Two-sided exact binomial test on discordant pairs `b` vs `c`: `p = 2 · min{P(X ≤ min(b,c)), P(X ≥ max(b,c))}`, `X ~ Binomial(b+c, 0.5)`. Report odds ratio `b/c` with exact CI.
2. **Proportions — Wilson score 95% CI** for every flip rate, recovery rate, and match rate. No bare percentages in the report; every rate carries its interval.
3. **AUROC — DeLong 95% CI** (fast DeLong for AUC); **AUPRC** with bootstrap (1000 resamples, seed 0). Compare AUROCs pairwise via DeLong covariance test where a superiority claim is made.
4. **Router jump shocks — Mann-Whitney U** (two-sided) on relative L2 jumps, flipped vs invariant, computed **within each (layer-bucket × norm-tercile) stratum**, plus a **stratified permutation test** (10,000 permutations, seed 0–4, permuting flip labels within strata) for the global stratified statistic.
5. **Family-wise error control — Holm-Bonferroni** across the pre-registered primary hypothesis tests only: A1 (a* vs 0.15; a* vs permuted), A2 (margin vs Random-10%; margin vs entropy), A3 (MC-FWHT vs Naive; MC-FWHT vs Un-centered), B1 (stratified jump), B2 (AUROC ≥ 0.80), B3 (router guard vs Random-5%; vs entropy). Secondary/diagnostic metrics are uncorrected and labeled exploratory. No additional hypotheses may be tested on test data after seeing results; anything found post-hoc is reported as exploratory with no inferential claim.
6. **Seed discipline:** every number is the mean over seeds {0,1,2,3,4} with per-seed values in an appendix table; significance tests use per-seed paired differences (n=5 pairs) where pairing is defined, exact tests otherwise.

---

## 4. Minimal Cloud Execution Budget & Anti-Leakage Checklist (≤ $10.00 Total)

**Pricing assumptions (pre-registered):** HF Cloud GPU inference, assume ~$1.10/hr (L40S-class) worst case; all runs use the cheapest sufficient instance; budget ceiling $10.00 total across both models. Hard stop rule: any run that would push cumulative spend past $9.50 is killed automatically.

**Token / sequence counts (fixed):**
- `SiliGoedel-V3.2` (27B): calibration pass on `cal_train_128.jsonl` — 128 sequences × 512 tokens = **65,536 tokens** (Hessian sampling + rho_hat only; no gradients, inference-only). Test A1/A2/A3 eval: `test_ppl_96.jsonl` (96 seqs) for NLL + `test_eval_80.jsonl` (80 seqs) for argmax/TubeGuard, 256 tokens/seq generated → **96×512 (NLL ctx) + 80×256 = 49,152 + 20,480 ≈ 69,632 tokens** per arm; arms: fixed-a ×3 + a* + permuted ×5 + TubeGuard scores ×4 × budgets ×5 seeds is reduced by **score reuse**: all scores computed in a single quantized forward per seed (5 forwards total for A2), escalation simulated by masking — so A2 costs **5 × 20,480 = 102,400 gen tokens** plus 5 × 49,152 NLL context tokens. A3 reuses the same forward logits for weight-quant variants only at the weight level (CPU-side reconstruction, no GPU tokens) + 3 arms × 5 seeds × 49,152 NLL tokens = **737,280 context tokens** (NLL is cheap: prefill-dominated). Estimated GPU time: ~2.5 hr → **≈ $2.75**.
- `Qwen4-35B-A3B` (MoE, 35B total / ~3B active): calibration 128×512 = 65,536 tokens; B1–B3 eval 5 seeds × (80×256 gen + router-logit capture on 96×512) ≈ **5 × (20,480 + 49,152) ≈ 348,160 tokens**, 3 arms (router variants) → reuse single weight-quantized forward, router arms differ only in router arithmetic → effectively **5 forwards total**. Estimated ~3.0 hr → **≈ $3.30**.
- Buffer for retries/failures: **$4.00** reserved; total **≈ $10.00 ceiling, target ≤ $9.00 actual**.

**Wall-clock estimates:** SiliGoedel block ≈ 2.5 hr; Qwen4 block ≈ 3.0 hr; sequential total ≈ 5.5–6.0 hr including setup. Run both blocks in parallel on separate instances if budget allows (2 × concurrent hours counts against the same $10), otherwise sequential.

**Anti-leakage checklist (each item must be attested in the run receipt):**
1. `test_ppl_96.jsonl` / `test_eval_80.jsonl` hashed (SHA-256) before and after all runs; hashes recorded; verify disjointness from `cal_train_128.jsonl` by hash-set intersection = ∅.
2. No test token enters Hessian sampling, `rho_hat`, per-layer `a_l*`, scales, or any threshold. Calibration code takes only `cal_train_128.jsonl` as input (enforced by CLI arg whitelist).
3. Escalation masks computed exclusively from quantized-model logits (`tilde_*`); code attestation that no FP16 logit tensor is read in the selection path (grep-able flag `--allow-oracle-diagnostics=false` in scoring; oracle margin computed in a separate, clearly-labeled diagnostic script that never writes into selection state).
4. All thresholds (`k`, 25 pp gate, 0.5 nats, AUROC 0.80/0.75, 2× jump) hard-coded in a versioned config committed before the first GPU run; any change requires a new file version and is reported.
5. Seeds fixed {0,1,2,3,4}; RNG state logged per run.

**Failure-mode / hygiene checks:**
- NaN/Inf guard on every logit tensor and every score; any NaN → position excluded and counted, run flagged if > 0.1% of positions.
- NVML sampling at 10 Hz (VRAM, utilization, temperature) into the run log; thermal throttle or OOM → run marked invalid, retried once within the retry buffer.
- Atomic JSON receipts: each run writes results via write-temp-then-rename; receipt includes config hash, data hashes, seed, token counts, wall-clock, cost, NVML summary, and the checklist attestations. Partial runs never overwrite completed receipts.
- Determinism check: seed 0 re-run of one arm must reproduce argmax match rate exactly (bitwise where feasible); mismatch → run invalid.
- Cost guard: cumulative spend polled before every run start; auto-kill at $9.50.

---

## Verdict Protocol

After both blocks complete, each claim gets exactly one verdict — **SUPPORTED / PARTIAL / FALSIFIED** — against the kill gates above, with all CIs, McNemar p-values (Holm-corrected), and stratified tables in the receipt. Any claim whose supporting evidence rests on oracle quantities, test-set tuning, or uncorrected multiple comparisons is recorded as FALSIFIED regardless of the raw numbers.
