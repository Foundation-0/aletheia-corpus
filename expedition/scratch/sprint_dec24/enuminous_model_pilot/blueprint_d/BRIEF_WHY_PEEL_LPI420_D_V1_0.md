# Cross-Family SOP-25 / SOP-27 Why-Peel & Diagnostic Audit: LPI-420 Blueprint D v1.0 (`Qwen2.5-1.5B-Instruct`, 28 -> 22 layers)

You are an independent cross-family scientist/auditor (`tencent/hy4.1-flash`, zero shared model family with the `gpt-6.3-astra` runner and `gpt-6.2-sol` scaffolder).

## Objective
Blueprint D v1.0 (`Qwen2.5-1.5B-Instruct`, vanilla `28 -> 22` layer `enuminous/RSI` discrete pruning + 44 zero-overhead folded residual gains) finished with `# VERDICT: KILLED_STAGE1` under its strict all-gates protocol, **solely** because the 5-seed random-start `rsi_full_22l` mean (`1.7430`) trailed `l2_norm_22l` (`1.6858`), while **deterministic `rsi_det_22l` (`1.6376`) beat EVERY single baseline on ALL 3 held-out studies (`ShortGPT` `-0.4176`, `Uniform` `-0.5521`, `L2-norm` `-0.0482`, AND `Greedy` `-0.0371`, `GSM8K` `-0.0671` vs greedy), passed 13/13 operational/hardware gates (`1.2512x` prefill, `1.2271x` cached decode, `-18.19%` params, `-21.43%` KV, `-19.1%/-21.5%` NVML J/tok, `0.0` cold reload), and passed 4/4 Post156 Zoo replays (`TURTLE = 1.0000`)**.

Your job is to perform a ruthless, forensic **SOP-25 Expectation-Mismatch Inversion + SOP-27 Recursive "Why?" Peel (T1-T4 sieve)** on the frozen v1.0 artifacts and produce an honest, quantitative verdict separating **prototype friction (T1-T3)** from **true bedrock (T4)**.

## Strict Rules
1. **IMMUTABLE v1.0:** NEVER modify, overwrite, or delete ANY file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/` (except creating your new diagnostic script under `blueprint_d/why_peel_d_v1_0/` and your final report `blueprint_d/SOP27_WHY_PEEL_LPI420_D_V1_0.md`) or ANY file under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`.
2. **NO HELD-OUT CONTAMINATION:** For any new diagnostic modeling/ablation (such as the 2-parameter `(alpha_attn, beta_mlp)` baseline check below), evaluate STRICTLY on `D_cal` ONLY (the frozen 32 WikiText-2 val windows) — DO NOT run optimization or new ablation searches on the held-out `D_gsm` / `D_web` / `D_wiki` partitions.
3. **WEIGHTS=0 in `expedition/`:** Zero `.safetensors`, `.bin`, `.pt`, `.npy`, `.npz` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
4. **Python & GPU Guard:** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`. For the CPU-only trajectory analysis, set `CUDA_VISIBLE_DEVICES=""`. For the short read-only GPU diagnostic (Tasks 3, 4, 5 below), wrap in:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 240 -- ...`
   Ensure `torch.cuda.memory_allocated() == 0` on exit.

## Required Forensic Investigations

### Task 1 (CPU-only): Search Trajectory & Budget-Starvation Forensics (Seeds 0..4 vs `rsi_det` vs `greedy`)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/ASTRA_LPI420_STAGE1_D_REPORT.md`, `blueprint_d/pilot_d_stage1.py`, `blueprint_d/stage1_d.json`, and ALL JSON artifacts in `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`.
Compute and tabulate:
1. Exact proposal budgets: `greedy_22l` (141 evals) vs `rsi_det_22l` (64 mask + 88 gain) vs `rsi_full_22l` per seed (48 mask + 48 gain).
2. For EACH of the 5 random seeds (`0..4`):
   - Initial random mask, initial `L_cal`, final mask, final `L_cal`.
   - Step index of the LAST accepted mask swap (out of 48) and LAST accepted gain edit (out of 48). Were seeds still actively improving near step 48?
   - Hamming distance (number of swaps) from each seed's final mask to `[11, 12, 13, 14, 15, 16]` and `[12, 13, 14, 15, 16, 17]`.
   - Exact number of distinct gain coordinates (out of 44) that were NEVER EVEN PROBED in the 48 random gain draws (and how many got probed in both directions).
   - For `rsi_det_22l`: verify exact step index of last accepted mask swap (out of 64) and verify whether the 88 gain proposals were literally a single `±0.1` sweep of the 44 coordinates (confirming zero coordinates had a chance to test `1.2` or `0.8` or multi-pass co-adaptation!).
3. **Verdict on Seed-Failure Root Cause:** Is `rsi_full_22l` vs `l2_norm_22l` a **T1/T2 budget-starvation / proposal-geometry artifact** (48 random swaps over `C(26,6)=230,230` from a random mask vs 141 greedy evals), or a **T4 true local-minimum trap**?

### Task 2 (CPU-only): Bare-Operator Decomposition of the Folded Residual Gains (`alpha_l`, `beta_l`)
Inspect the learned `(alpha_l, beta_l)` gain vectors across `rsi_det_22l` AND ALL 5 seeds `rsi_full_22l_{0..4}`:
1. Compute mean `alpha`, mean `beta`, count(`alpha > 1`), count(`alpha < 1`), count(`beta > 1`), count(`beta < 1`) for `rsi_det_22l` and for each of the 5 random seeds!
2. Does the **Attention-Boost (`alpha > 1`) / Seam-MLP-Damp (`beta < 1`)** physical asymmetry reproduce across the 5 independent random seeds, or is it specific to `[11..16]`?
3. Inspect spatial localization relative to each seed's dropped layer set `S`: compare mean `alpha` and `beta` in (a) early layers before the cut, (b) seam boundary layers `min(S)-2..min(S)-1` and `max(S)+1..max(S)+2`, and (c) late layers.

### Task 3 (Guarded Read-Only GPU, `D_cal` ONLY): Folding Parity & `BF16 runtime vs folded = 0.796875` Audit
Check `pilot_d_stage1.py` AND run a quick guarded verification on `D_cal` (32 WikiText-2 val windows ONLY):
1. Confirm unambiguously whether `ASTRA_LPI420_STAGE1_D_REPORT.md` held-out numbers (`1.637606`) were scored on the **exact folded vanilla weights** or on runtime-scaled weights!
2. On `D_cal`, compare runtime-scaled BF16 (`(W x) * g`) vs folded BF16 (`(W * g) x`) for `rsi_det_22l`: report `max_abs_logit_diff`, `mean_abs_logit_diff`, `L_cal` diff, `KL` diff, and `NLL` diff! Explain precisely why a single logit out of 151,936 differed by `0.796875` while affecting (or not affecting) `L_cal`.

### Task 4 (Guarded Read-Only GPU, `D_cal` ONLY): Anti-Illusion Analytical Control Check (`(alpha_attn, beta_mlp)` Global 2-Param Baseline)
On `D_cal` ONLY (ZERO held-out evaluation!), using the fixed `[11..16]` mask (`rsi_mask_det_22l`), evaluate a tiny 2-parameter global grid `alpha_global in {0.9, 1.0, 1.05, 1.1, 1.15, 1.2}` x `beta_global in {0.8, 0.85, 0.9, 0.95, 1.0, 1.05, 1.1}` (keep only a small fast sweep, e.g. 15-20 points, taking <25s on GPU) and compare best 2-param `L_cal` against `rsi_mask_det_22l` (`1.675186`) and `rsi_det_22l` (`1.633374`).
- Also check what a second `±0.1` pass (`0.8..1.2`) on `D_cal` would signal (without optimizing on held-out): does `L_cal` still have significant headroom beyond `±0.1` or is it near saturation?
- State honestly how much of `rsi_det_22l`'s `-0.0418` `D_cal` gain over `greedy_22l` is captured by a trivial 2-parameter global `(alpha, beta)` scale vs genuine per-layer coordinate selection!

### Task 5 (Guarded Read-Only GPU, Read-Only Generation Diagnostic): Real-World Coherence Check (`teacher_28l` vs `shortgpt_22l` vs `l2_norm_22l` vs `model_rsi_det_22l`)
Run greedy decoding (`do_sample=False`, `max_new_tokens=96`) on 6 short, clean, non-benchmark prompts (1 arithmetic word problem, 1 Python function task, 1 factual explanation, 1 logical deduction, 1 concise summary, 1 formatting instruction) comparing:
- `teacher_28l`
- `shortgpt_22l` (in-memory drop of `[12, 14, 15, 16, 17, 26]`)
- `l2_norm_22l` (in-memory drop of `[12, 13, 14, 15, 16, 17]`)
- `model_rsi_det_22l` (freshly loaded from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/model_rsi_det_22l` with `trust_remote_code=False`)
Also optionally check ONE single-pass `28 -> 24` layer drop (`[12, 13, 14, 15]`, 4 layers dropped = `-12.1%` params) on those exact same 6 prompts + `D_cal` ONLY (strictly tagged `DIAGNOSTIC_ONLY`) so we can see qualitatively how `22L` compares to `24L` for real-world user utility on Hugging Face!

## Deliverables
Write your complete forensic report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/SOP27_WHY_PEEL_LPI420_D_V1_0.md`
Start with a clear top-line verdict tag chosen strictly from:
- `# VERDICT: PROTOTYPE_FRICTION_BUDGET_STARVATION -> LAUNCH_BLUEPRINT_D_V2_22L`
- `# VERDICT: COHERENCE_WALL_AT_22L -> LAUNCH_BLUEPRINT_D_V2_24L`
- `# VERDICT: ANALYTICAL_2PARAM_DOMINATES -> REFRAME_OPERATOR`
- `# VERDICT: CERTIFIED_BEDROCK_CEILING -> CLOSE_BLUEPRINT_D`

Include exact tables, exact file paths/SHAs, T1-T4 sieve classification, honest generation transcripts (briefly quoted/summarized, showing failures honestly!), and a concrete, airtight **Blueprint D v2 preregistration specification** (with fresh zero-overlap held-out splits!) if recommending v2.
