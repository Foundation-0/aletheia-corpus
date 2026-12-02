# Task: Stage M1b — Train, Ablate, Quantize (<=1 MiB Pure-Stdlib INT8), & Verify `aletheia-homing-cx`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** Run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch training and `python3 -I -B` (pure stdlib, NO PyTorch/NumPy) for inference & verification. Keep `WEIGHTS=0` inside `$HOME/Projects/expedition/` (store ALL model binaries in `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/`). Zero raw `/home/` paths in any file.

## 1. Finish & Run `test_build_dataset.py` on the M1a-v2 Dataset (`8,382` runs)
- Verify `track-s254-aletheia-micromodels/m1_homing_cx/test_build_dataset.py` covers the v2 `transcript.jsonl`-joined dataset (`trajectories_v2.jsonl`, `8,382` runs: `train=5448`, `val=1257`, `test=1677`) with R5 causality & chronological monotonicity tests, and run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) — ALL must PASS!

## 2. Train & Honestly Ablate 4 Models (`track-s254-aletheia-micromodels/m1_homing_cx/train_homing_cx.py`)
Load `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/data/trajectories_v2.jsonl` strictly respecting the chronological splits (`train=5448`, `val=1257`, `test=1677`). Compute feature standardization (`mean`, `std`) strictly on **`train` ONLY** (zero val/test leakage!).
Train with deterministic seeds (`seed=42`, plus multi-seed stability check on `seeds=[42, 137, 2026]` for the top 2 models!) predicting causal prefix-step probability `p_fail_or_stall(t)` at every step `t = 1..20` (so the model learns to score ANY live partial prefix `t`!):
1. **`B0_heur`** (deterministic heuristic null): weighted rule on live `error_token_delta`, `bigram_repeat_ratio`, `velocity_ratio`, and `unique_line_ratio` (tuned on `val` only).
2. **`B1_logreg`** (strong classical linear baseline): L2-regularized logistic regression over causal prefix summary stats `(x_t, running_mean(x_{<=t}), running_max(x_{<=t}), delta(x_t - x_{t-1}))`.
3. **`B2_gru`** (parameter-matched standard recurrent baseline): standard 1-layer GRU (`hidden=64` or `96`, `~50K–100K` params, NO `SO(2)` ring phase) + linear head.
4. **`CX_homing`** (Desert-Ant Central-Complex `SO(2)` Ring-Phase + Gated Vector Path Integrator, `~50K–160K` params):
   - Input projection `u_t = W_in x_t + b_in`
   - Learnable phase-velocity generator `dtheta_t = W_theta [x_t, h_{t-1}] + b_theta` driving block-2×2 exact orthogonal **`SO(2)` rotation** `R(dtheta_t) h_{t-1}` (modeling cyclic/orbiting worker trajectories vs monotonic convergence!)
   - Leaky homing gate `z_t = sigmoid(W_z [x_t, h_{t-1}] + b_z)` and candidate update `c_t = tanh(W_c [x_t, R(dtheta_t) h_{t-1}] + b_c)`
   - Path-integrated state `h_t = (1 - z_t) * (R(dtheta_t) h_{t-1}) + z_t * c_t`
   - Multi-output head: calibrated `p_fail_or_stall`, scalar `homing_score = tanh(W_h h_t)` (`+1`=converging, `-1`=orbiting/failing), and discrete state `{CONVERGING, ORBITING, DRIFTING, UNCERTAIN}` with an explicit confidence/abstention band (calibrated on `val` only!).

Evaluate ALL 4 models on **strictly held-out chronological `test` (`1,677` runs)** across:
- Early-warning prefix **`t = 4` (`20%`)**, **`t = 8` (`40%`)**, **`t = 12` (`60%`)**, and **`t = 20` (`100%`)**: exact AUROC, PR-AUC, F1 (threshold chosen strictly on `val`!), Brier score, and ECE!
- Secondary unseen **STALL_TIMEOUT slice** (`20` real stalls in `test`, NEVER tuned on!): report exact AUROC & Recall@FPR<=10% at `t <= 8` and `t = 20`!
- **Law-3 Honesty:** Do NOT fudge or cherry-pick! If `CX_homing` beats `B0`/`B1`/`B2`, report exact lift; if `B2_gru` or `B1_logreg` ties/beats `CX_homing`, report honestly and promote whichever verified architecture genuinely wins on `val`!

## 3. Quantize to `<= 1.0 MiB` INT8 + Pure-Stdlib Zero-Dep Inference Engine
- Quantize the promoted model (`CX_homing` — or verified winner) to symmetric per-tensor/per-row **INT8** (with exact FP32 scales + `mean`/`std` + calibration params + SHA-256 integrity header) in `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/`:
  - `model_int8.json` or `model_int8.bin` + `config.json` + `SHA256SUMS` (strictly `<= 1.0 MiB` total!).
- Write **`track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py`**:
  - **100% PURE PYTHON STDLIB (`python3 -I -S -B` — ZERO PyTorch, ZERO NumPy, ZERO third-party imports!)**, `0` bare `assert`s, `O_NOFOLLOW` + SHA-256 verification on checkpoint load!
  - Accepts either a trajectory feature stream OR a live `.log` file path (`--log <path>`), computes causal prefix features on the fly (stripping any terminal footer!), runs the INT8 `CX_homing` step-by-step, and emits strict JSON (`p_fail_or_stall`, `homing_score`, `homing_state`, `confidence`, `n_steps`, `latency_ms`, `model_sha256`).
  - Benchmark bit-parity vs PyTorch FP32 reference (`max_abs_err <= 0.02`), p50/p99 CPU inference latency per step & per 20-step trajectory (`target <= 2.0 ms`), and RSS overhead (`<= 10 MiB`, `0` GPU).

## 4. Strict Verification (`3x -I` + Domain-Valid R5 Negative Controls + `audit-check`)
Write `track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py` (`0` bare `assert`s) testing:
- Exact PyTorch FP32 vs Pure-Stdlib INT8 numerical parity (`max_abs_err <= 0.02` across 50 real test trajectories).
- **R5 Control 1 (Shuffled-Label Null):** Permute train labels deterministically, re-fit fast linear/CX probe, verify test AUROC collapses near `0.50` (`< 0.58`) and fails `KG-1`!
- **R5 Control 2 (Corrupted Checkpoint Fail-Closed):** Flip 1 byte in temp copy of INT8 checkpoint → `homing_infer.py` MUST reject with SHA mismatch error!
- **R5 Control 3 (Strict Prefix Causality):** Mutate lines after step `t=8` in a real log → `homing_infer.py` output at step `t=8` MUST be bit-for-bit identical!
- **R5 Control 4 (Zero-Dep Isolation):** Run `homing_infer.py` under `python3 -I -S -B` (site-packages disabled!) verifying zero external imports and `<5 ms` latency.
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on ALL M1 tests AND run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` — ALL PASS!

## 5. Artifacts & Final Receipt (`<= 18 lines`)
Write:
- `track-s254-aletheia-micromodels/m1_homing_cx/STAGE_M1_VERDICT.json` (all metrics, multi-seed std, `KG-1..KG-4` verdicts, model size, latency, SHAs, honest winner declaration).
- `track-s254-aletheia-micromodels/m1_homing_cx/STAGE_M1_REPORT.md` (clean Law-4/Law-5 technical report, zero raw `/home/` paths).
- `scratch/M1B_HOMING_CX_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
  - Exact 4-model test table (`B0_heur`, `B1_logreg`, `B2_gru`, `CX_homing`) at `t=8 (40%)` and `t=20 (100%)` (AUROC, F1, Brier) + unseen `STALL_TIMEOUT` slice recall/AUROC.
  - Promoted model params, INT8 disk size (`KiB`), pure-stdlib p50/p99 latency (`ms`), PyTorch parity `max_abs_err`, `KG-1..KG-4` verdict.
  - `3x -I` + `R5` + `audit-check` results + SHA-256s of `STAGE_M1_VERDICT.json`, `homing_infer.py`, and INT8 checkpoint.
