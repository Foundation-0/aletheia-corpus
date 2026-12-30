SINGLE agent; 0 workflow tools.

# Task: Independent SOP-25 x SOP-27 Recursive Why-Peel & T1-T4 False-Bedrock Sieve on LPI-420 Blueprint A

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/`.

## Strict Constraints
- **CPU-only!** Always set `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` and use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`. Do NOT touch CUDA, GPU locks, or Lean.
- **Immutable Artifacts:** Do NOT modify ANY existing file (`stage1_a.json`, `pilot_a_stage1.py`, `zoo_replay_a.py`, `SHA256SUMS_A`, `ASTRA_LPI420_STAGE1_A_REPORT.md`, `checks/`, `checks_gpu/`, or anything under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/`). Put ALL diagnostic scripts and outputs strictly under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/why_peel_a/`.
- **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** Save only small JSON/MD diagnostics, zero `.pt/.pth/.safetensors/.bin` files.
- **Zero bare `assert`s** in any Python script you write.

## Context & Expectation Mismatch (`SOP-25`)
Blueprint A (`Qwen2.5-1.5B-Instruct` frozen BF16 backbone + rank-8 FP32 selective next-byte readout `B diag(a) A h` + `enuminous/RSI` 64-step discrete single-coordinate search over `a ∈ {0, 0.5, 1, 1.5, 2}^8`) completed on RTX 3080 Laptop GPU in `62.9 s`, `2.98 GiB` VRAM, cold reload `max_abs_logit_diff = 0.0` (`ASTRA_LPI420_STAGE1_A_REPORT.md`):
- Both searches beat `grad_only` hugely across all 3 studies: `rsi_coord` beat `grad_only` by `+0.03947` (GSM8K), `+0.04972` (ARC-C), `+0.06950` (C4 en) (`+1,950` net utility points across 36,864 bytes!).
- Against matched 65-eval `uniform_search`: `rsi_coord` won `ARC-C` (`+0.009196`, `[49]=+0.000081` PASS), won `C4 en` (`+0.008301`, `[49]=-0.000326`), lost `GSM8K` (`-0.001709`, `-21` points), giving `macro ΔU = +0.005263` (below `+0.01`) and `TURTLE = +0.188146` (above `0.18`, `2/3` positives, `1` veto -> `KILLED_STAGE1`).
- **Two sharp questions to resolve immediately on the frozen CPU features already saved in `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/`:**
  1. Why did `rsi_coord` beat `uniform_search` on `ARC-C` (+113 pts) and `C4 en` (+102 pts) yet flip slightly negative on `GSM8K` (-21 pts)?
  2. How much of the huge `+0.053` macro jump over `grad_only` is **genuine per-coordinate directional selection (`enuminous/RSI`)** vs **trivial 1-DOF temperature/scale damping** vs **simply reverting toward the frozen base Qwen (`a = 0`)**?!

## Required Diagnostic Peels (Strictly Diagnostic on Captured Features — No New Claims)
1. **Exact Frozen-Base (`a = 0`) & 1-DOF Scalar Baselines (`T2` Basis/Metric Swap — CRITICAL!):**
   - Load the frozen captured features + tied base byte logits + frozen `grad_only` adapter (`A`, `B`) from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/` on CPU (first verifying native reproduction of `grad_only`, `rsi_coord`, and `uniform_search` utilities to `< 1e-12`!).
   - Evaluate ALL of these baselines on calibration (`WikiText-2 [1024,1152)` — note: check if calibration features were saved or reconstruct only what is on disk; if calibration features were not saved, evaluate on the 3 held-out studies and clearly flag if a baseline is oracle-swept vs calibration-fit!):
     - **Base Qwen only (`a = [0]*8`, zero adapter!):** What is the selective utility `U`, coverage, and false-emit rate of the raw frozen `Qwen2.5-1.5B-Instruct` byte logits BEFORE any rank-8 adapter?! Did cross-entropy `grad_only` (`a = [1]*8`) actually degrade selective utility relative to `a = 0`, and does `rsi_coord` beat BOTH `a = 0` AND `grad_only`?!
     - **1-DOF uniform adapter scaling (`a = α · [1]*8`)** across `α ∈ {0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0}` (and best scalar `α*` on calibration if saved, or grid on each study clearly labeled diagnostic!).
     - **1-DOF global logit temperature scaling (`logits / T`)** across a grid `T ∈ [0.7, 2.0]` (clearly labeled calibration-fit vs diagnostic oracle!).
   - Compare `rsi_coord` (`8` directional gains) directly against `a = 0` (base Qwen), `grad_only` (`a = 1`), optimal 1-DOF `α*`, and optimal 1-DOF temperature `T*`!
2. **Coordinate-Level & Byte-Class Tomography (`T3` Dual/Decomposition):**
   - Inspect each of the 8 rank-1 components `k = 0..7` of `B[:, k] @ A[k, :]`: singular norm `||B[:,k]||_2 * ||A[k,:]||_2`, top boosted/suppressed bytes in `B[:, k]` (digits `0-9`, whitespace, punctuation, uppercase/lowercase ASCII, non-ASCII), and single-coordinate leave-one-out / zeroing impact `ΔU(a_k: 1 -> 0)` on GSM8K, ARC-C, and C4 en!
   - Specifically explain **WHY zeroing `a_3` gave `+0.0356` calibration utility** and **WHY the 4 differing coordinates `(a_0, a_2, a_4, a_5)` between `rsi_coord` (`[0.5, 1, 2, 0, 0.5, 1, 1.5, 0]`) and `uniform_search` (`[0, 1, 1.5, 0, 2, 0.5, 1.5, 0]`) helped ARC-C (+113) & C4 en (+102) but hurt GSM8K (-21)**! Decompose the exact `ΔC - 2ΔW` on GSM8K, ARC-C, and C4 en by target byte class (`digits 0-9`, `math/punct`, `whitespace`, `ASCII letters`, `other`)!
3. **Multi-Seed & Dimensional Scaling Audit (`T1` Capacity/Budget/Seed Split):**
   - Check if calibration features are saved on disk; if NOT saved on disk, run a fast synthetic/study-level stability check OR inspect `freeze.json` / `checks_gpu/trajectory.csv` to analyze search efficiency (`8/64` vs `3/64` accepted, exact fraction of coordinate neighbors that improve vs full random draws in `{0, 0.5, 1, 1.5, 2}^8`, and theoretical scaling `O(d)` vs `O(5^d)` when rank increases from `r=8` to `r=32` or `r=64`!).
   - If calibration features ARE saved (or reconstructible on CPU only if fast — do NOT load 3 GB Qwen on CPU!), run 20 seeds of `rsi_coord` vs `uniform_search` on calibration and evaluate held-out macro `ΔU` across all 20 seeds! (If calibration features are not cached on disk, skip 20-seed calibration replay and note that honestly; do NOT load the 1.5B backbone on CPU!)
4. **Recursive "Why?" Peel & T4 Bedrock Classification:**
   - Peel `Why 1 -> Why 2 -> Why 3 -> Why 4 -> ...` to explicit T4 verdict (`TRUE_BEDROCK_CERTIFIED` or `FALSE_BEDROCK_SUSPECT` with exact layer) and state the exact minimal design insight for **Blueprint A2** (if `FALSE_BEDROCK_SUSPECT`) or honest stop (if `TRUE_BEDROCK_CERTIFIED`).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/SOP27_WHY_PEEL_LPI420_A.md` starting with:
- `# SOP-27 WHY-PEEL: LPI-420 BLUEPRINT A`
- Explicit T4 tag (`TRUE_BEDROCK_CERTIFIED` or `FALSE_BEDROCK_SUSPECT`)
- Complete comparison table: Base Qwen (`a=0`), `grad_only` (`a=1`), 1-DOF `α*`, 1-DOF `T*`, `uniform_search`, `rsi_coord` across GSM8K, ARC-C, C4 en
- Complete rank-8 coordinate anatomy (`k=0..7` norms, top bytes, per-study leave-one-out `ΔU`) + byte-class decomposition of GSM8K `-21` vs ARC-C `+113` vs C4 en `+102`
- Exact recursive Why-Peel and actionable recommendation for Blueprint A2 / `enuminous` model-level work.
