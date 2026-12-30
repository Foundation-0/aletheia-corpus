# Task: Resume `LPI-420` Blueprint E — Dedicated Stage 1 Calibration & Freeze (`--stage1-search`)

## Objective & Strict Rules
- Execute **Stage 1 (`--stage1-search`)** of the locked **Blueprint E** (`Qwen2.5-1.5B-Instruct-RSI-Zoo`, intact 28 layers) on the RTX 3080, reusing the already-committed & verified **Stage 0** adapters (`adapters_e.json` SHA-256 `8b1ac789f3852107bb25313062e2fcf0f4220b657d0901a39ddc2f4bad673bb8`, 4 adapters, 880 optimizer steps) under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`.
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e`
- **NEVER edit or weaken any locked protocol file (`SHA256SUMS_E`, `stage1_e.json`, `partitions_e.json.gz`, `pilot_e_stage1.py`, `search_e.py`, `gpu_e.py`, `zoo_replay_e.py`).**
- **Keep `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.** Zero `__pycache__` in `blueprint_e/`.
- **Strict environment:** `PYTHONDONTWRITEBYTECODE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1`.
- **Strict Host Guard (`K-06`):** Wrap the live GPU call with:
  ```bash
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3660 -- \
    env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 \
    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_e_stage1.py --stage1-search --timeout 3600
  ```
  (Note: if `pilot_e_stage1.py --stage1-search` finishes in e.g. 40–55 minutes and atomically commits `freeze_e.json`, STOP cleanly after verifying `freeze_e.json` and GPU teardown — Stage 2 `--stage2-eval` will run immediately in its own dedicated fresh budget so neither stage ever races a wall-clock alarm!)

## Exact Execution Sequence
1. **Pre-Flight Check:**
   - Run `sha256sum -c SHA256SUMS_E` (20/20 OK).
   - Confirm `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/adapters_e.json` SHA-256 = `8b1ac789f3852107bb25313062e2fcf0f4220b657d0901a39ddc2f4bad673bb8` and all 4 adapter `.pt` files intact.
   - Check `nvidia-smi` (`< 300 MiB`, `0%`) and `MemAvailable >= 12 GiB`.
2. **Execute Guarded Stage 1 (`--stage1-search --timeout 3600`):**
   - Run the exact guarded command above. (Optionally sample `nvidia-smi` power/VRAM in a lightweight background logger that stops cleanly when the command finishes, ensuring zero stray processes!)
3. **Post-Run Verification:**
   - Confirm GPU teardown: `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` (`< 50 MiB`, `0%`).
   - Verify `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/freeze_e.json` exists, is valid JSON, and record its SHA-256 + exact calibration summary (`Rotation` orthogonal vs raw deterministic endpoint comparison, 125-point global grid best, 5-seed `RSI` vs 5-seed `uniform_search` calibration statistics, selected 7 generation arms, proposal count = `1,721`, trial count = `1,731`, cache-hit count, wall time, peak VRAM, NVML energy).
   - Verify `sha256sum -c SHA256SUMS_E` (20/20 OK), zero `__pycache__`, `WEIGHTS=0` in `expedition/`.
   - Append a concise Stage-1 Freeze Receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

## Required Deliverable
Write a concise, exact Stage-1 freeze report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/ASTRA_LPI420_STAGE1_FREEZE_REPORT.md`
Start line 1 with:
- `# VERDICT: STAGE1_FROZEN_READY_FOR_STAGE2` (if `freeze_e.json` committed cleanly and all integrity checks pass), OR
- `# VERDICT: STAGE1_TIMEOUT_NEEDS_DIAGNOSIS` / `# VERDICT: BLOCKED` (if Stage 1 itself exceeds 3,600s or errors — include exact proposal-rate timing `s/proposal` and exact bottleneck profile!).
Include exact `freeze_e.json` SHA-256, wall-clock runtime, peak VRAM, NVML telemetry, calibration comparison table across deterministic raw vs orthogonal Rotation, global 3-param, uniform merge, 5-seed RSI, and 5-seed uniform search, plus the exact `--stage2-eval` resume command.
