# Task: M1b Finisher — Complete `aletheia-homing-cx` Training, Pure-Stdlib INT8 Export, & Verification

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT FOCUS DIRECTIVE:**
- **DO NOT touch, edit, debug, or re-run `build_dataset.py` or `test_build_dataset.py`!** Use the frozen dataset `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/data/trajectories_v2.jsonl` (`8,382` runs) as-is!
- First run ONE shell command (`ls -la track-s254-aletheia-micromodels/m1_homing_cx/ $HOME/hf-releases/aletheia-micromodels/m1-homing-cx/`) to inspect whatever the prior run already wrote (reuse existing `train_homing_cx.py` if present and clean!).
- Run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch training, and `python3 -I -S -B` (pure stdlib, ZERO PyTorch/NumPy) for `homing_infer.py` verification.
- Keep `WEIGHTS=0` in `$HOME/Projects/expedition/`. Zero raw `/home/` paths anywhere. Do NOT modify shared ledgers yet.

## Fast Training Budget (`<= 60s` total runtime!)
- Set `torch.set_num_threads(4)`, `batch_size=256`, `epochs=18`, `hidden=64` (32 block-2×2 `SO(2)` phasor pairs in `CX_homing`) — vectorized over `(B, T=20, F=19)` tensors, 3 seeds (`[42, 137, 2026]`) will train in `<45s` total on CPU!
- Fit feature `mean`/`std` strictly on **`train` ONLY** (`5,448` runs).
- Compare 4 models honestly on strictly held-out chronological **`test` (`1,677` runs)** at `t=4 (20%)`, `t=8 (40%)`, `t=12 (60%)`, `t=20 (100%)` + unseen **`STALL_TIMEOUT` (`20` runs)** slice:
  1. `B0_heur` (deterministic rule on live error/repeat/velocity/unique features, tuned on `val` only)
  2. `B1_logreg` (L2 logistic regression on causal prefix summaries)
  3. `B2_gru` (parameter-matched 1-layer GRU `hidden=64`, 3 seeds)
  4. `CX_homing` (Desert-Ant Central-Complex `SO(2)` block-2×2 rotation + gated vector path integrator `hidden=64`, 3 seeds, outputting `p_fail_or_stall`, `homing_score ∈ [-1, +1]`, and calibrated `homing_state ∈ {CONVERGING, ORBITING, DRIFTING, UNCERTAIN}` with abstention band!).
- **Law-3 Honesty:** Promote whichever architecture genuinely wins on `val` without fudging; report all 4 transparently!

## Export & Pure-Stdlib Zero-Dep Inference (`<= 1.0 MiB` INT8)
- Export quantized INT8 checkpoint + scales + `train` `mean`/`std` + calibration params + `config.json` + `SHA256SUMS` to `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` (strictly `<= 1.0 MiB` total!).
- Write **`track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py`** (100% pure Python stdlib — MUST pass under `python3 -I -S -B` with site-packages disabled!, `0` bare `assert`s, `O_NOFOLLOW` + SHA-256 verification on checkpoint load):
  - Supports `--log <path>` (extracts exact same 19 causal prefix features live while stripping terminal footers!) and `--features-json <path>`, emitting strict JSON (`p_fail_or_stall`, `homing_score`, `homing_state`, `confidence`, `n_steps`, `latency_ms`, `model_sha256`).
  - Measure exact PyTorch FP32 vs pure-stdlib INT8 parity (`max_abs_err <= 0.02` across 50 test runs) and pure-stdlib p50/p99 CPU latency (`target <= 2.0 ms`).

## Strict Verification (`3x -I` + R5 + `audit-check`)
- Write `track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py` (`0` bare `assert`s):
  - Parity test (`max_abs_err <= 0.02`), `R5` shuffled-label null (AUROC collapses near `0.50` < `0.58`), `R5` 1-byte corrupted checkpoint SHA fail-closed, `R5` prefix-causality invariance (mutating suffix `t > 8` cannot change `t=8` output bit-for-bit!), `R5` `python3 -I -S -B` isolation test!
- Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `test_homing_cx.py` AND `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` — ALL PASS!

## Final Artifacts & Receipt (`<= 18 lines`)
Write `STAGE_M1_VERDICT.json`, `STAGE_M1_REPORT.md`, and `scratch/M1B_HOMING_CX_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with:
- Exact 4-model test table (`t=8` and `t=20`: AUROC, PR-AUC, F1, Brier) + unseen `STALL_TIMEOUT` slice.
- Promoted model params, INT8 size (`KiB`), pure-stdlib p50/p99 latency (`ms`), parity `max_abs_err`, `KG-1..KG-3` verdicts, `3x -I` + `R5` + `audit-check` results, and SHA-256s.
