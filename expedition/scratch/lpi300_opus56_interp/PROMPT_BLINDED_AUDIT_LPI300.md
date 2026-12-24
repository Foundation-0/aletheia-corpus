# Blinded Adversarial Quality Audit: Multi-Model Interpretability & Architecture Lab

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/`
Python environment: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`

You are an independent, strictly blinded scientific referee evaluating a research package produced by an anonymous researcher. Do NOT inspect any `.log` files in this directory; inspect ONLY the research deliverables below.

## Files Under Audit
- `NOVEL_INTERP_CONCEPTS.md`
- `EMPIRICAL_FINDINGS_AND_ARCH_OPTIMIZATIONS.md`
- `interp_instruments.py`
- `run_multi_model_lab.py`
- `run_joint_probe.py`
- `verify_lpi300_interp.py`
- `multi_model_findings.json`
- `showcase_gui_stream.json`
- `joint_smollm2-360m.json`
- `joint_qwen2.5-0.5b.json`

## Audit Tasks (Complete in <= 240 seconds)
1. **Independent Reproducibility & Exact Math Verification:**
   - Run `verify_lpi300_interp.py` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), check `0` bare `assert`s in `verify_lpi300_interp.py` and `interp_instruments.py`, and verify identical stdout SHA-256.
   - Audit `interp_instruments.py` mathematically line-by-line:
     - Is `FM(FA h) - FA(FM h) = R_M - R_A` genuinely exact and correctly implemented?
     - Is the Tangent Light Cone forward-mode JVP correctly capturing Q/K/V/softmax/norm/MLP derivatives without hidden detachment or numerical artifacts?
     - Are the matched null controls (same-norm random perturbation, cross-token rescaled write, head-relabelling null, token-swap null) mathematically fair or subtly biased/confounded?
   - Write an independent zero-shared-code check script (`audit_recompute_stats.py`) that recomputes the headline numbers reported in `EMPIRICAL_FINDINGS_AND_ARCH_OPTIMIZATIONS.md` directly from `multi_model_findings.json`, `joint_smollm2-360m.json`, and `joint_qwen2.5-0.5b.json` (including the `1.07-1.35x` vs `~1.0x` cross-token null, the `6.6x` encoder vs decoder spread ratio, the depth-controlled Spearman `0.63`/`0.59`, and the selective parallel block `3/4` win / `Qwen2.5 12L` failure!). Flag EVERY single discrepancy, rounding slip, or statistical confound!
2. **Brutal Scientific Quality & Novelty Assessment (Honest `N0`/`N1`/`N2`):**
   - Score each of the 4 built instruments + 1 design concept on:
     (a) Mathematical cleanliness & non-triviality (1-10),
     (b) Genuine novelty vs existing mechanistic interpretability literature (`N0` / `N1` / `N2`),
     (c) Signal-to-noise & insight value (does it actually reveal something standard logit lens / norms / knockout miss?).
   - Audit the 4 architectural optimization proposals in Section B: are they genuinely observation-grounded and sharp, or generic ML advice / weak small-sample extrapolations?
   - Audit the researcher's scientific honesty: did they oversell, hide failures, or accurately flag weaknesses & confounders?
3. **Deliverables:**
   - **`BLINDED_QUALITY_AUDIT.md`**: Full structured referee report with exact independent recomputation table, mathematical bug/confound list (if any), novelty scorecard, architectural proposal critique, and final verdict (`PASS` / `PARTIAL` / `FAIL` + overall frontier-research score `X/10`).
   - **`RECEIPT_BLINDED_AUDIT.md`** (<= 22 lines): Verdict, score `X/10`, exact number of headline claims verified vs disputed, R4 check SHA-256, top 3 strengths, top 3 weaknesses/gaps, SHA-256 of `BLINDED_QUALITY_AUDIT.md` & `audit_recompute_stats.py`.
