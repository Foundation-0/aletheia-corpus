# Task: Finish LPI-420 Blueprint C CPU-Only Verification, SHA256SUMS_C & Scaffold Report

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/`.

## Strict Constraints
- **STRICTLY CPU-ONLY — DO NOT TOUCH CUDA OR GPU!** Another worker currently owns the RTX 3080 Laptop GPU for Blueprint A. Every Python command MUST set `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`.
- Do NOT touch ANY files outside `blueprint_c/` (leave `pilot_stage1*`, `blueprint_a/`, `ASTRA_*`, `SOP27_*`, `AUDIT_LOG.md` untouched).
- **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** Zero `.pt/.pth/.safetensors/.bin` files created in `expedition/`.

## Context
The prior run already authored `pilot_c_stage1.py`, `stage1_c.json`, `stage1_runtime.py`, and `zoo_replay_c.py` inside `blueprint_c/` and timed out only while making `--dry-run` avoid importing `torch` so CPU dry-run RSS stays `< 500 MiB` (NumPy-only dry-run path, just like `blueprint_a/pilot_a_stage1.py`).

## Steps to Complete
1. Inspect existing files in `blueprint_c/` (`stage1_c.json`, `pilot_c_stage1.py`, `stage1_runtime.py`, `zoo_replay_c.py`, `checks/`).
2. Ensure `--dry-run` uses lazy `torch` import (NumPy-only for `--dry-run` so RSS stays `< 500 MiB` and wall time `< 10 s`), while preserving exact `--stage1` GPU functionality (checking `torch.cuda.device_count() == 1 and total_memory >= 7 * 2**30` and logging actual device name, output root `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/`).
3. Verify ALL Blueprint C dry-run mathematical invariants cleanly:
   - Exact orthogonality `||T^T T - I||_inf < 1e-6` for `T = blockdiag(R_θ) D blockdiag(H_64/8)`
   - Exact FP equivalence `x W^T == (x T) (W T)^T`
   - LUT4 quantization + forward KL + `enuminous/RSI` discrete single-coordinate search (`ΔKL > 10^-12` on `{-2,-1,0,1,2}π/16`) vs `rot_random` vs `unrotated_lut4`
   - Exact bitwise `S_16` LUT-index/codebook permutation invariance (`max_abs_diff == 0.0`)
   - Paired PCG64 bootstrap and zero 64-byte cross-partition overlap across WikiText-2 train and A/B/C study partitions.
4. Run R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) on BOTH:
   - `pilot_c_stage1.py --dry-run` -> save `checks/{normal,opt,werror}.json` and verify byte-identical SHA-256, `< 10 s`, `< 500 MiB` RSS.
   - `zoo_replay_c.py --fixtures` -> verify 3/3 byte-identical PASS.
5. Verify `0` bare `assert`s across `blueprint_c/*.py` and `WEIGHTS=0` new weight files in `expedition/`.
6. Write `blueprint_c/SHA256SUMS_C` (pinning `stage1_c.json`, `pilot_c_stage1.py`, `stage1_runtime.py`, `zoo_replay_c.py`, license notices, and check receipts) and compute concat SHA-256 of `stage1_c.json + pilot_c_stage1.py` (and `stage1_runtime.py` if separate).
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/BLUEPRINT_C_SCAFFOLD_REPORT.md` starting with `# STATUS: READY_FOR_STAGE1_GPU` (or `# STATUS: BLOCKED` with exact reason), summarizing exact rotation math, offline foldability vs online overhead analysis, RTX 3080 Laptop GPU VRAM & time budget, R4 3/3 hashes, exact launch command, and pending `AUDIT_LOG.md` append line (do NOT edit `AUDIT_LOG.md` now).
