# Worker Brief — Execute `LPI-420` Blueprint E Stage-2 Evaluation, Vanilla Export & Isolated Replay on RTX 3080

**Strict Guardrails & Provenance:**
- **ZERO edits** to any locked file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/SHA256SUMS_E` (verify `sha256sum -c SHA256SUMS_E` 20/20 OK BEFORE and AFTER!).
- **ZERO weights** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (`WEIGHTS=0`). All checkpoints, `freeze_e.json`, `verdict_e.json`, and vanilla `trust_remote_code=False` Hugging Face exports stay under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`.
- **ALWAYS wrap GPU execution with the canonical host guard** (NEVER use any stale copy under `publish/`!):
  `time env PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3660 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/pilot_e_stage1.py --stage2-eval --timeout 3600`
- GPU hardware on this host is **NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB VRAM)**.

---

## Step 1 — Pre-Flight Integrity Verification (Read-Only)
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/`, run `sha256sum -c SHA256SUMS_E` -> MUST be 20/20 OK.
2. Verify `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/freeze_e.json` exists, is valid JSON, and matches the SHA-256 recorded in `ASTRA_LPI420_STAGE1_FREEZE_REPORT.md`.
3. Verify `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` shows idle GPU (`< 300 MiB`).

## Step 2 — Run Blueprint E Stage-2 Evaluation & Vanilla Export on RTX 3080
Run the guarded command above (`pilot_e_stage1.py --stage2-eval --timeout 3600`), logging stdout/stderr to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/stage2_eval_run.log`.
Verify:
- Exit code `0`
- Clean GPU teardown immediately after (`nvidia-smi` `< 50 MiB` and `0%` util)
- `verdict_e.json` written cleanly under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/` (record exact path + SHA-256)
- Vanilla `trust_remote_code=False` Hugging Face model export present (if `PROMOTE_TO_STAGE2` or if exported unconditionally by `pilot_e_stage1.py`; inspect exact directory contents and file sizes)
- Real NVML telemetry present (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`)

## Step 3 — Isolated CPU Measured Replay Verification
With `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`, run the locked isolated replay verification script (`zoo_replay_e.py --measured`, checking exact CLI flags in `zoo_replay_e.py` first!) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` and verify exact bit/score parity against `verdict_e.json`.

## Step 4 — Post-Run Hygiene & Complete Report
1. Re-run `sha256sum -c SHA256SUMS_E` -> MUST remain 20/20 OK.
2. Confirm `find [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e -name __pycache__ | wc -l` == `0` and ZERO `.safetensors`/`.bin`/`.pt` files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
3. Check disk headroom via `df -h /home`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/ASTRA_LPI420_STAGE2_EVAL_REPORT.md` starting with the exact verdict header from `verdict_e.json` (e.g. `# VERDICT: PROMOTE_TO_STAGE2` or `# VERDICT: STOP_KILL_GATE_TRIPPED`).
Include:
- Exact Stage-1 freeze summary (`freeze_e.json` SHA-256, selected active/inactive layer/head edits, wall time)
- Complete Stage-2 scorecard: 17 held-out NLL/KL, 7 greedy tasks (including MBPP / math / logic / calibration), 6-prompt chat outputs summary, vs `Qwen2.5-1.5B-Instruct` base and prior `B/A1/C/A2/D` baselines
- Kill-gate pass/fail checklist (every single gate from preregistration!)
- Exact NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, peak VRAM MiB, wall time)
- Isolated `zoo_replay_e.py --measured` parity result
- Exported checkpoint path, file list, sizes, and `trust_remote_code=False` verification status
- `SHA256SUMS_E` 20/20 BEFORE==AFTER confirmation & clean GPU teardown receipt
