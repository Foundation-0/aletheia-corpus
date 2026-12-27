# EXP-1 (CPU-Only): Does `tensor-xray` Spectral Forensics (BBP / PR / Kurtosis) Predict the `SphereMap-v2` Tier 1 `LUT4` `down_proj` Cliff Before Quantization?

You are testing a falsifiable, zero-GPU scientific transfer (`EXP-1`) directly on our already-cached BF16 checkpoints and live RTX 3080 SQNR receipts for **`XHToken/Spark-X2.6-4B`** and **`Nanbeige/Nanbeige4.3-3B`**!

## Strict Safety & Hygiene (`K-06`, `WEIGHTS=0`, `R4`)
- `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, **ZERO new downloads**, **ZERO weight files written inside `expedition/`**!
- Use `$HOME/.venvs/aletheia-gpu/bin/python -I -B` (has `numpy`, `safetensors`, `scipy`/`torch` CPU) and read the cached BF16 safetensors directly from `$HOME/.cache/huggingface/hub/` (or wherever `spark_x26_v2_release` / `nanbeige43_v2_release` read them — check their logs/scripts!).
- Keep RAM strictly bounded: stream one tensor at a time, delete immediately, `gc.collect()` if needed!

## Exact Protocol & Preregistered Kill Gate
1. Load per-tensor SQNR (Tier 1 `LUT4` and Tier 2 `IH-4`) from:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/metrics/spark_x26_v2_eval_receipt.json` (or `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/spark_x26_v2_eval_receipt.json`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/metrics/nanbeige43_v2_eval_receipt.json`
2. For EVERY quantized W4 linear matrix (or at minimum ALL `down_proj` matrices + a stratified sample of `>=40` non-`down_proj` matrices across early/mid/late layers of BOTH models — if fast enough with randomized/Gram SVD on CPU, run ALL 180 Spark + ALL 154 Nanbeige W4 matrices!):
   - Compute exact **unrounded** (fixing `tensor-xray`'s 5-decimal rounding bug!) spectral & outlier features:
     - `s1_over_s2` (BBP top gap)
     - `s1_over_bulk` (BBP spike vs median singular value)
     - `pr` (Participation Ratio $(\sum \sigma_i^2)^2 / \sum \sigma_i^4$)
     - `kurtosis` (excess kurtosis of entries) and `max_over_rms` ($\|W\|_\infty / \text{RMS}(W)$)
     - `col_max_over_rms` and `row_max_over_rms` (channel-wise outlier spikes!)
   - **Matched Control / Null Check:** Correlate EVERY predictor against:
     - `tier1_lut4_sqnr_db` (especially `down_proj` unrotated vs rotated `other_w4` separately, so we do NOT confound `rotate_down=False` with intrinsic weight geometry!)
     - `sqnr_gain = tier2_ih4_sqnr_db - tier1_lut4_sqnr_db`
     - Within `down_proj` ONLY (all `36` Spark `down_proj` + all `22` Nanbeige `down_proj`, ZERO rotation confound!): compute exact **Spearman $\rho$** (with exact permutation p-value over `2,000` shuffles!) between each spectral/outlier feature and `tier1_lut4_sqnr_db`!
3. **Kill Gate (Honest Law 3/4):**
   - **PASS** if within-`down_proj` Spearman $|\rho| \ge 0.50$ (and permutation $p < 0.01$) on BOTH models for `s1_over_s2`/`s1_over_bulk`/`pr` (spectral predictor) OR identify clearly if entry-level `max_over_rms`/`kurtosis` beats BBP spectral ratios!
   - **FALSIFIED / PARTIAL** if BBP `s1/s2` has $|\rho| < 0.50$ within `down_proj` — report honestly which exact bare operator (`max_over_rms`, `kurtosis`, `PR`, or `BBP`) actually predicts the `L35.down_proj` (`17.97 dB`) and `L21.down_proj` (`19.30 dB`) cliff!
4. **Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv/`):**
   - `exp1_bbp_cliff_check.py` (clean, reproducible, ZERO bare `assert`s, `3x R4` verified on compact cached feature table if full SVD takes >30s, or full script deterministic!)
   - `exp1_bbp_cliff_results.json`
   - `FINDINGS_EXP1_BBP.md` (`<=25` lines): exact table of within-`down_proj` Spearman $\rho$ & permutation $p$ for BBP (`s1/s2`, `s1/bulk`), `PR`, `kurtosis`, `max_over_rms` on BOTH Spark-X2.6-4B and Nanbeige4.3-3B, exact values on `L35.down_proj` and `L21.down_proj`, and clear `PASS`/`FALSIFIED` verdict!
