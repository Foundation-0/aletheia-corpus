You are the Adversarial Falsification & Experimental Methodology Specialist on a 3-continent research council for the **Macroscopic Wilkinson Tube Unification** (`EXP-TUBEGUARD-1`), running live off-host GPU experiments on `SiliGoedel-V3.2` (27B Qwen3.5 dense hybrid formal prover) and `Qwen/Qwen4-35B-A3B` (40-layer, 256-expert, top-8 MoE) under a strict `$10.00` total cloud budget.

Write a rigorous, adversarial falsification & experimental design blueprint to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/COUNCIL_LPI69_EU_VIBE.md`. Your job is to try to **FALSIFY** every unification claim and prevent circular validation, data leakage, post-hoc threshold tuning, or weak baselines! Do NOT browse unrelated repos; write the complete file directly.

### Required Sections

1. **Adversarial Attack on Every Claim (5 Ways `EXP-TUBEGUARD-1` Could Be a Mirage):**
   - Attack Claim 1 (`PC-WSC` exact per-layer $a_\ell^*$ vs fixed $a=0.15$): How could $a_\ell^*$ fail to beat $a=0.15$ (e.g. Hessian sample-size rank deficiency $N < d$, non-Gaussian outlier activations, or layer-to-layer downstream error amplification weighting mismatch)?
   - Attack Claim 2 (Logit-Margin `TubeGuard` vs Random & Entropy): Why might simple output entropy $H(p)$ or max-prob $1 - p_{(1)}$ match or beat raw margin $\Delta_{\mathrm{logit}} = z_{(1)} - z_{(2)}$? Why is comparing quantized $\tilde{\Delta}_{\mathrm{logit}}$ (observable at inference!) against ground-truth FP16 $\Delta_{\mathrm{logit}}$ (oracle, NOT observable at inference!) a classic leakage bug? **Demand strict inference-observable scoring (`tilde_Delta` from the quantized model ONLY, zero oracle peeking!).**
   - Attack Claim 3 (`NVFP4` Block-16 Mean-Centered `FWHT` vs un-centered `FWHT`): Under what weight/activation distributions (e.g. zero-mean LayerNorm outputs!) does mean-centering give ~0 gain or waste bits storing the DC mean?
   - Attack Claim 4 (`Qwen4-35B-A3B` MoE Router Top-$k$ Cliff & $O(1)$ Jump Shock): Why could flipped tokens appear to have larger L2 error merely because they are harder/higher-norm tokens (confounding by $\|h\|_2$ or layer depth)? Design a norm-matched / layer-stratified control!
   - Attack Claim 5 (Upstream Drift / False-Safe Failure Mode): Design an explicit diagnostic measuring the exact fraction of argmax flips that occur when quantized $\tilde{\Delta}_{\mathrm{logit}}$ is in the TOP 50% (false-safe blindspot!).

2. **Exact Falsifiable Kill Gates & Matched Null Matrix:**
   - Specify exact mathematical definitions, sample sizes, seeds, and hard PASS / PARTIAL / FALSIFIED criteria for:
     - **Test A1 (`SiliGoedel-V3.2` Hessian & $a_\ell^*$):** exact Cholesky stability, weighted reconstruction error $\mathrm{tr}((W-\tilde{W})H(W-\tilde{W})^\top)$, and held-out Lean prompt NLL vs fixed $a \in \{0.0, 0.01, 0.15\}$ AND layer-permuted $a_\ell^*$ null!
     - **Test A2 (`SiliGoedel-V3.2` `TubeGuard`):** strict inference-observable scores (`tilde_margin`, `tilde_margin / rho_hat`, `tilde_entropy`, `5-seed Random`), budgets $k \in \{1\%, 2\%, 5\%, 10\%, 20\%\}$, exact flip-recovery rate, full-token exact argmax match rate, NLL recovery, AUROC + AUPRC, and exact kill gate (`>= 25 pp` over Random-10% at `<= 10%` escalation!).
     - **Test A3 (`NVFP4` Block-16 $\Phi_{16}$ + Mean-Centered `FWHT`):** exact comparison of Naive E2M1 block-16 vs Un-centered `FWHT` + E2M1 vs Mean-Centered `FWHT` + E2M1 (accounting honestly for DC mean bit overhead!).
     - **Test B1–B3 (`Qwen4-35B-A3B` MoE Router Cliff & Router-`TubeGuard`):** weights+router quantized vs router-FP16 vs router+MC-FWHT across all 40 MoE layers; exact Top-8 Jaccard & flip rate; AUROC of inference-observable $\tilde{\Delta}_{\mathrm{router}}$; norm-normalized relative L2 jump shock $\|\tilde{y} - y\|_2 / \|y\|_2$ on flipped vs invariant tokens (stratified by layer & input norm!); Router-`TubeGuard` at `<= 5%` budget vs 5-seed Random-5% null!

3. **Exact Statistical Inference Protocol (Zero P-Hacking):**
   - Exact McNemar test (two-sided exact binomial on discordant pairs) for paired argmax match comparisons (`TubeGuard` vs Entropy, `MC-FWHT` vs Naive/Uncentered).
   - Wilson score 95% confidence intervals for all flip rates, recovery rates, and AUROC bootstrap / DeLong 95% CIs.
   - Mann-Whitney U + stratified permutation test for router-flipped vs router-invariant L2 jump shocks.
   - Holm-Bonferroni family-wise error correction across all primary hypothesis tests.

4. **Minimal Cloud Execution Budget & Anti-Leakage Checklist (`<= $10.00`):**
   - Give concrete token counts, sequence counts (using held-out `test_ppl_96.jsonl` / `test_eval_80.jsonl` strictly disjoint from `cal_train_128.jsonl`), wall-clock time estimates, and failure-mode checks (e.g. NaN/Inf guards, NVML 10 Hz sampling, atomic JSON receipts) so both HF Cloud experiments finish cleanly under `$10.00` total with irrefutable evidence.

Write the complete document to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/COUNCIL_LPI69_EU_VIBE.md` now.
