# Task: Focused Stage M1b — Train, Ablate, Quantize (<=1 MiB Pure-Stdlib INT8), & Verify `aletheia-homing-cx`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT FOCUS DIRECTIVE (DO NOT ORBIT!):**
- **DO NOT touch, edit, debug, or re-run `build_dataset.py` or `test_build_dataset.py`!** The dataset `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/data/trajectories_v2.jsonl` (`8,382` runs, `train=5448`, `val=1257`, `test=1677`, `19` causal features, `T=20` bins) is ALREADY built and frozen!
- Go DIRECTLY to writing `train_homing_cx.py`, running it ONCE (CPU-only `CUDA_VISIBLE_DEVICES=""` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`), exporting `<=1.0 MiB` INT8 weights to `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/`, writing pure-stdlib `homing_infer.py`, running `test_homing_cx.py` (`3x -I` + R5 + `audit-check`), and writing `STAGE_M1_VERDICT.json`, `STAGE_M1_REPORT.md`, and the `<=18L` receipt!
- Keep `WEIGHTS=0` inside `$HOME/Projects/expedition/`. Zero raw `/home/` paths in any file.

## 1. Train & Honestly Ablate 4 Models (`track-s254-aletheia-micromodels/m1_homing_cx/train_homing_cx.py`)
- Inspect the first 2 lines of `trajectories_v2.jsonl` + `dataset_manifest.json` so feature names & JSON keys match 100%.
- Fit standardization (`mean`, `std`) strictly on **`train` ONLY** (`5,448` runs).
- Train/fit 4 models predicting causal step-wise `p_fail_or_stall(t)` for every `t = 1..20` (fast vectorized mini-batch CPU training — `15–25` epochs takes `<45s` total on `5,448 × 20 × 19`!):
  1. **`B0_heur`**: deterministic rule on live `error_token_delta`, `bigram_repeat_ratio`, `velocity_ratio`, `unique_line_ratio` (weights/threshold tuned on `val` only).
  2. **`B1_logreg`**: L2-regularized logistic regression on causal prefix summary stats `(x_t, running_mean(x_{<=t}), running_max(x_{<=t}), x_t - x_{t-1})`.
  3. **`B2_gru`**: parameter-matched 1-layer standard GRU (`hidden=64`, `~16K–64K` params, NO `SO(2)` ring phase) + linear head.
  4. **`CX_homing`**: Desert-Ant Central-Complex **`SO(2)` Ring-Phase + Gated Vector Path Integrator** (`hidden=64`, `32` block-2×2 `SO(2)` phasor pairs, `~25K–80K` params):
     - `dtheta_t = W_theta [x_t, h_{t-1}] + b_theta` driving exact orthogonal block-2×2 `SO(2)` rotation `R(dtheta_t) h_{t-1}`
     - `z_t = sigmoid(W_z [x_t, h_{t-1}] + b_z)`, `c_t = tanh(W_c [x_t, R(dtheta_t) h_{t-1}] + b_c)`
     - `h_t = (1 - z_t) * (R(dtheta_t) h_{t-1}) + z_t * c_t`
     - Heads: `p_fail_or_stall`, `homing_score = tanh(W_h h_t)`, and discrete state `{CONVERGING, ORBITING, DRIFTING, UNCERTAIN}` with calibrated abstention band (calibrated strictly on `val`!).
- Run 3 seeds (`[42, 137, 2026]`) for `B2_gru` and `CX_homing` (report mean ± std!).
- Evaluate ALL 4 models on **strictly held-out chronological `test` (`1,677` runs)** at `t = 4 (20%)`, `t = 8 (40%)`, `t = 12 (60%)`, and `t = 20 (100%)` (AUROC, PR-AUC, F1 with `val`-selected threshold, Brier, ECE) PLUS the unseen **`STALL_TIMEOUT` slice** (`20` stalls in `test`, AUROC & Recall@FPR<=10%!).
- **Law-3 Honesty:** Promote whichever architecture genuinely achieves best `val` early-warning (`t <= 8`) + full AUROC without cherry-picking; report all 4 transparently!

## 2. Export `<= 1.0 MiB` INT8 + Pure-Stdlib Zero-Dep `homing_infer.py`
- Quantize promoted model (and if `CX_homing` wins or ties within `0.005`, export `CX_homing`!) to symmetric per-row INT8 + scales + `train` `mean`/`std` + calibration params + SHA-256 integrity manifest in `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` (`model_int8.json` or `.bin` + `config.json` + `SHA256SUMS`, strictly `<= 1.0 MiB`!).
- Write **`track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py`**:
  - **100% PURE PYTHON STDLIB (`python3 -I -S -B` — ZERO PyTorch, ZERO NumPy!)**, `0` bare `assert`s, `O_NOFOLLOW` + SHA-256 verification on checkpoint load.
  - Supports `--log <path>` (computes exact same 19 causal prefix features live while stripping terminal footers!) AND `--features-json <path>`, emitting strict JSON (`p_fail_or_stall`, `homing_score`, `homing_state`, `confidence`, `n_steps`, `latency_ms`, `model_sha256`).
  - Benchmark PyTorch FP32 vs pure-stdlib INT8 parity (`max_abs_err <= 0.02` across 50 test trajectories) and pure-stdlib p50/p99 CPU latency (`target <= 2.0 ms`).

## 3. Strict Verification (`3x -I` + R5 Negative Controls + `audit-check`)
- Write `track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py` (`0` bare `assert`s):
  - Parity test (`max_abs_err <= 0.02`), `R5` shuffled-label null (AUROC drops to `~0.50` < `0.58`, fails `KG-1`), `R5` 1-byte corrupted checkpoint SHA fail-closed, `R5` prefix-causality invariance (altering lines after `t=8` cannot change `t=8` output bit-for-bit!), `R5` `python3 -I -S -B` zero-dep isolation check!
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_homing_cx.py` AND `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` — ALL PASS!

## 4. Artifacts & Final Receipt (`<= 18 lines`)
Write `STAGE_M1_VERDICT.json`, `STAGE_M1_REPORT.md`, and `scratch/M1B_HOMING_CX_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with:
- Exact 4-model test table (`t=8` and `t=20`: AUROC, PR-AUC, F1, Brier) + unseen `STALL_TIMEOUT` slice.
- Promoted model params, INT8 size (`KiB`), pure-stdlib p50/p99 latency (`ms`), parity `max_abs_err`, `KG-1..KG-3` verdict, `3x -I` + `R5` + `audit-check` results, and SHA-256s.
