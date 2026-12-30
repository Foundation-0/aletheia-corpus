# Independent Cross-Family SOP-25 x SOP-27 Why-Peel: LPI-420 Blueprint A2 v1.1 (`Qwen2.5-1.5B-Instruct` Rank-32 + `enuminous/RSI`)

## Mission & Strict Rules
- You are an independent cross-family CPU-only (`CUDA_VISIBLE_DEVICES=""`) scientist performing a rigorous **SOP-25 (Expectation-Mismatch Inversion) x SOP-27 (Recursive "Why?" Peeling + T1-T4 False-Bedrock Sieve)** on **Blueprint A2 v1.1** (`# VERDICT: KILLED_STAGE1`, yet **PASSED Post156 Zoo `TURTLE = 0.2299` `supported` `accepted` vs `uniform_T`**!).
- **Strictly read-only on ALL frozen files and release artifacts:** Do NOT edit any existing file in `blueprint_a2/` or `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/`. Write ONLY one new file:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/SOP27_WHY_PEEL_LPI420_A2_V1_1.md`
- **CPU-only:** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` to run exact counterfactual diagnostics directly on the saved frozen features under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/` (`cal/gsm/arc/web.features.safetensors`, `grad_T.safetensors`, `rsi_det.safetensors`, `base_T.safetensors`, plus `checks_gpu_v1_1/` JSONs).
- **Strict epistemic labeling:** Every counterfactual computed on the already-scored 384 A2 rows MUST be explicitly labeled **DIAGNOSTIC ONLY (NOT fresh held-out validation)**.

## Required Reading (On Disk)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/ASTRA_LPI420_STAGE1_A2_V1_1_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/stage1_a2_v1_1.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/pilot_a2_stage1_v1_1.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/checks_gpu_v1_1/transitions.json` (and any other JSONs in `checks_gpu_v1_1/` and `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/`)

## Exact Questions & Counterfactual Probes to Execute on Saved Features (CPU-Only)
1. **Why did `rsi_T` & `rsi_det` CRUSH `uniform_T` (`3/3` studies, `3/3` positive `[49]` bounds, `TURTLE = 0.2299 / 0.1981` `supported` `accepted`) AND beat `grad_T` on WikiText-2 calibration (`+0.0101 / +0.0092`), ARC-C (`+0.0032`, `17/20` seeds), and C4 en (`+0.0025`, `16/20` seeds), YET lose to `grad_T` on GSM8K (`-0.0064`, `0/20` seeds) and raise false-emission rate on ALL THREE studies?**
   - **Probe 1 (Amplification `g_j > 1` vs Damping/Pruning `g_j < 1` counterfactual on `rsi_det` & all 20 `rsi_T` seeds):**
     - Split `rsi_det`'s gain vector `g` into:
       (a) `g_damp_only = min(g, 1.0)` (keep ONLY `{5,12} -> 0` and `{7,8,19} -> 0.5`; reset amplified `{1,17,2,6,9,13,16}` to `1.0`)
       (b) `g_boost_only = max(g, 1.0)` (keep ONLY `{1,17} -> 2.0` and `{2,6,9,13,16} -> 1.5`; reset damped coords to `1.0`)
       (c) **Per-coordinate single-edit attribution** for all 32 coordinates (especially coord `1` `-> 2.0`, coord `17` `-> 2.0`, coords `5, 12 -> 0`): compute exact `Delta U`, `Delta false_emission`, `Delta coverage`, and `A->C / A->W / C->A / W->A` on WikiText-2 cal AND on GSM8K / ARC-C / C4 en!
     - Does `g_boost_only` cause the GSM8K collapse (`0/20` seeds) and universal false-emission rise, while `g_damp_only` suppresses false emissions across all 3 studies? Report exact numbers!
   - **Probe 2 (Byte-class & confidence-margin stratification of GSM8K `A->W = 197` vs `A->C = 259`):**
     - Stratify GSM8K transitions by target byte class (digits `0-9`, math operators/punctuation, ASCII letters, whitespace/newlines) and by `grad_T` confidence band near `tau = 0.67` (`[0.55, 0.67)` vs `[0.67, 0.80)`). What exact token/byte pattern did coord `1`/`17` (`x2.0`) misfire on in GSM8K?
2. **Why did Blueprint A1 (`r=8`) gain `+0.0295` over `grad + T=1.5` across ALL 3 studies (including GSM8K), while Blueprint A2 (`r=32`) gained `-0.0002` over `grad_T`?**
   - Compare the baseline strength (`r=8` `grad + T=1.5` was `+0.0792` macro vs `r=32` `grad_T` = `+0.1895` macro — `2.4x` higher!) AND check the singular-value / alignment structure of the rank-32 head (`A`, `B` in `grad_T.safetensors`): does rank-32 leave ANY single pathological "letter-inflator" component like A1's `Component 3`, OR did rank-32 distribute the representation smoothly so no single coordinate prune gives a `> +0.01` free lunch?
3. **Probe 3 (Diagnostic upper bound on linear-readout coordinate scaling — `T4` Sieve!):**
   - Run two fast CPU diagnostic searches on `cal.features.safetensors` ONLY (zero peeking at held-out during search!), then measure diagnostic transfer on `gsm/arc/web.features.safetensors`:
     (a) **Damping-only grid** `g_j in {0, 0.25, 0.5, 0.75, 1.0}` (`rsi_det` + 20-seed `rsi`, with `T*_grad = 1.5` and with refit) — does banning `g_j > 1` lower false emissions below `grad_T` AND raise GSM8K/ARC-C/C4 transfer?
     (b) **Risk-averse calibration objective** `U_cal = (C - 3.0 * W) / N` (or `2.5 * W`, or penalizing `false_emission_rate <= false_grad`) on `{0, 0.5, 1.0, 1.5, 2.0}` and on `{0, 0.25, 0.5, 0.75, 1.0}` — does risk-averse calibration fix the `A->W` false-emission leak?
     (c) **Oracle ceiling check (strictly labeled ORACLE UPPER BOUND!):** Even if you knew the best single-coordinate or greedy damping/scaling vector on held-out features, how much utility over `grad_T` (`0.1895` macro) is ACTUALLY achievable by rescaling the 32 fixed `grad_T` coordinates (`{0, 0.5, 1, 1.5, 2}` vs `{0, 0.25, 0.5, 0.75, 1}`)? Compare that ceiling to the `+0.005` promotion gate!
4. **T1-T4 Sieve Verdict & Strategic Model-Build Recommendation for `LPI-420`:**
   - Classify A2 v1.1 under T1-T4:
     - **Path 1 (`REPAIR_TO_A3`):** If Probe 3(a/b) shows a clean, principled calibration-only fix (`damping-only` or `risk-averse` RSI) reliably beats `grad_T` by `>= +0.005` AND lowers false emissions on all 3 studies on diagnostic features -> specify exact Blueprint A3 for fresh never-seen partitions!
     - **Path 2 (`PIVOT_TO_TRUE_DISCRETE_BACKBONE_RSI` — Future-Back Inversion):** If Probe 3(c) proves that scaling 32 fixed linear readout coordinates after rank-32 AdamW + `T*` hits a **true structural ceiling (`< +0.005` realistic transfer over `grad_T`)**, state that bedrock bound clearly AND design the highest-EV **true model-level `enuminous` architecture** where gradient descent CANNOT compete — e.g.:
       - Full-backbone discrete layer/head/block pruning or gating (`56` attn/MLP blocks or `336` heads across all 28 layers of `Qwen2.5-1.5B-Instruct` or `LFM3-1.7B`) using `enuminous/RSI` directly on exact non-differentiable downstream utility / accuracy-vs-compute Pareto frontier, OR
       - Discrete learned early-exit / layer-skip thresholds (`28` discrete exit gates on `Qwen2.5-1.5B`) optimizing non-differentiable `(Utility - lambda * Compute)` via `enuminous/RSI`, OR
       - Direct non-differentiable abstention / calibration-free policy or `Moth` raw-byte n-gram + zero-init gate (`Blueprint B2`)!

## Output Format
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/SOP27_WHY_PEEL_LPI420_A2_V1_1.md` starting with:
`# SOP-25 x SOP-27 Why-Peel: LPI-420 Blueprint A2 v1.1`
followed by a crisp executive verdict line (`REPAIR_TO_A3` vs `CERTIFIED_LINEAR_READOUT_CEILING -> PIVOT_TO_BACKBONE_RSI`), exact tables for Probes 1, 2, 3a, 3b, 3c, T1-T4 classification, and concrete next build prescription. Zero fluff, zero hallucinated numbers, every diagnostic number clearly tagged.
