# SOP-25 / SOP-27 Expectation-Mismatch Why-Peel: GPU Strike 22 (Dory-2.0-4B — KEEP_V1)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike22_dory_m2_deconv/ASTRA_GPU_STRIKE22_REPORT.md` and its `deliverable/results/` JSONs (`decision.json`, `audit.json`, layer drift/error JSONs, `PROTOCOL.md`), plus compare against `gpu_strike16_balanced_release` (`Dory v1`) and `gpu_strike20_gauss_seidel_deconv` / `gpu_strike21_lfm3_breakthrough` (`LFM3 v2`).

## Core SOP-25 Anomaly to Invert
On `LFM3-1.7B` (hybrid conv + attention), second-pass local student-covariance scale deconvolution (`M2` / `M2_damp` / `GS_S1 γ=0.90`) beat `v1` on `4/4` splits (`+5.61 / +4.17 / +4.48 / +6.03 pp`, `51/56` wins).
On `Dory-2.0-4B` (GDP linear attention + 202 distinct LUT4 tables + 29 INT8 projections), the **EXACT SAME local-mode pass-2 (`J85`, `J90`, `M2`, `G90`, `G100`)**:
1. **LOWERED local projection error in EVERY layer** (largest in MLPs),
2. **IMPROVED reference PPL on ALL 3 test splits** (`20.95 -> 20.58`, `5.13 -> 5.10`, `9.25 -> 9.24`), AND improved Top-1% on GSM8K & ARC-C,
3. **REDUCED reflected-KL ratio `R`** (`4.05/3.48/5.28 -> 3.04/3.06/3.92`),
4. **YET INCREASED accumulated drift across ALL THREE layer families and REGRESSED forward KL on every split (`-2.10 / -6.28 / -2.20 pp` vs `v1`, only `7/24` wins)!**

## Required Analysis (`<= 110` lines, exact file:line & numbers)
1. **Peel 1 (Why local MSE ↓ caused accumulated drift ↑ and KL ↑ on Dory while winning on LFM3):** Inspect exact layer-wise local error vs accumulated drift JSONs in Strike 22 (`deliverable/results/`), and compare how `Dory v1` (`gpu_strike16_balanced_release`) was fitted vs how `LFM3 v1` (`gpu_strike18`) was fitted! Did `Dory v1` ALREADY use a student-covariance / drift-canceling target (`W_q X_s ≈ W_f X_t`) that local-mode (`W_q X_s ≈ W_f X_s`) *undid*, OR does GDP linear-attention state recurrence amplify upstream drift `X_s - X_t` when fitted locally on `X_s`? Isolate the exact equation!
2. **Peel 2 (Why PPL improved on ALL 3 splits while KL regressed on ALL 3 splits):** Exact cross-entropy decomposition `H(p_data, p_q) - H(p_data, p_t)` vs `KL(p_t || p_q)` — why did `J85` lower `H(p_data, p_q)` (`20.95 -> 20.58`) AND raise Top-1% on GSM8K/ARC-C while raising `KL(p_t || p_q)`? Check temperature/logit-norm/entropy shifts!
3. **Peel 3 (T1–T4 False-Bedrock Sieve):** Which assumptions from `LFM3` (`Strike 20/21`) were falsified as architecture-specific rather than universal?
4. **Peel 4 (Concrete Architectural Law + Next Experiment Prediction):** Formulate the exact falsifiable architectural hypothesis differentiating `LFM3`, `Dory`, and `Gemma-4` (Strike 23), AND specify the exact 1-arm fix (`drift-canceling target W_f X_t` on student inputs `X_s`, or `KL`-weighted/Hessian-weighted scales, or `γ < 0.5` shrinkage) that should be tested on `Dory` if Peel 1 points to a clean fix!

Write output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike22_dory_m2_deconv/SOP27_WHY_PEEL_GPU_STRIKE22.md`.
