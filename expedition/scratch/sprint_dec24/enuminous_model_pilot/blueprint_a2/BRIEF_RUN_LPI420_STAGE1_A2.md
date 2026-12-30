# LPI-420 Blueprint A2 Stage-1 Live RTX 3080 Laptop GPU Execution

## Context & Strict Rules
- Execute **Blueprint A2** (`Qwen2.5-1.5B-Instruct` Apache-2.0 rank-32 calibrated selective-readout adapter + `enuminous/RSI` 20-seed single-coordinate search & deterministic `rsi_det` deployable checkpoint, 128 fresh untouched rows per study across `GSM8K`, `ARC-Challenge`, `C4 en`) on our local **NVIDIA GeForce RTX 3080 Laptop GPU (8 GB VRAM, 31 GiB RAM)**.
- **Zero Claude / H4 strict.** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1` and `PYTHONDONTWRITEBYTECODE=1`.
- **Immutability of Frozen Preregistration:** Do NOT edit `stage1_a2.json`, `pilot_a2_stage1.py`, `zoo_replay_a2.py`, `RSI_LICENSE.txt`, or `SHA256SUMS_A2`! If anything fails before/during execution, log the exact error cleanly and stop without altering frozen files.
- **WEIGHTS=0 in `expedition/`:** ALL outputs (adapters, features, calibration/study receipts, replay JSON, decision) MUST stay under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2/` (NEVER inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`).

## Required Reading (On Disk)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/BLUEPRINT_A2_SCAFFOLD_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/SHA256SUMS_A2`

## Step 1: Pre-GPU Integrity & Preregistration Lock
1. Verify `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2 && sha256sum -c SHA256SUMS_A2` -> MUST PASS 100%.
2. Verify `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2/` does not already exist (or is clean).
3. Verify the Blueprint A2 Stage 1 preregistration block (`069220a0060aadd6f2d3d5f0a59f7208a415330187b8283444a926d3e36d4830`) is ALREADY present once in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` using `grep -F -- "069220a0060aadd6f2d3d5f0a59f7208a415330187b8283444a926d3e36d4830" [REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (already appended at line 11720; do NOT append a duplicate!).
4. Check `nvidia-smi` confirms GPU is idle (`< 300 MiB` used) before launching. (Do NOT halt on trivial shell flag typos in your own verification commands — fix your shell flag and proceed to Step 2; only halt if an actual frozen hash, GPU gate, or runner check fails!)

## Step 2: Guarded GPU Execution + External NVML Telemetry
1. Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/checks_gpu/` for stdout/stderr, NVML CSV/JSON telemetry, cold-reload check, and measured Zoo replay logs.
2. Start a lightweight background NVML sampler (polling `nvidia-smi --query-gpu=timestamp,power.draw,memory.used,utilization.gpu,temperature.gpu --format=csv,noheader,nounits` every 1 second into `checks_gpu/nvml_trace.csv`, cleanly killed in a `trap` when the GPU run ends) so we get real `nvml_avg_power_w`, `nvml_peak_power_w`, `nvml_energy_j`, `energy_wh_run`, and `nvml_peak_mem_mib` (with standard laptop-GPU board-power disclaimer).
3. Run the preregistered Stage-1 command under `host_resource_guard.py`:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2 &&
   time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_a2_stage1.py --stage1
   ```
   (Verify the exact `host_resource_guard.py` path before running; check `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`.)

## Step 3: Independent Offline Measured Zoo Replay, Cold Reload & Hygiene Checks
1. Run offline CPU measured replay with CUDA hidden:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2 &&
   CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_a2.py --measured
   ```
   Save stdout/JSON into `checks_gpu/` and verify exact match with the runner's measured decision!
2. Verify cold reload of `rsi_det.safetensors` (and `rsi_seed0`, `grad_T`, `base_T`, `uniform_seed0`) from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2/` in a fresh subprocess, confirming `max_abs_logit_diff <= 1e-5` (report exact float value!).
3. Confirm `sha256sum -c SHA256SUMS_A2` STILL passes 100% after execution.
4. Confirm GPU teardown (`nvidia-smi` `< 50 MiB`, `0` stray python processes) and `WEIGHTS=0` new weight files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
5. Record SHA-256 digests of all saved adapter `.safetensors` files under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2/` in the report.

## Step 4: Write Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/ASTRA_LPI420_STAGE1_A2_REPORT.md` starting on line 1 with:
`# VERDICT: PROMOTE_TO_STAGE2` OR `# VERDICT: KILLED_STAGE1`
(strictly matching the preregistered all-gates rule with zero post-hoc editing!).
Include:
- Exact preregistration hashes, `SHA256SUMS_A2` pass, `verify_base(full=True)` confirmation, actual GPU name (`NVIDIA GeForce RTX 3080 Laptop GPU`), wall time, peak PyTorch reserved VRAM, external NVML power/energy/VRAM telemetry, GPU teardown, and `WEIGHTS=0`.
- Complete calibration table: `T*_base`, `T*_grad`, `T*_rsi_det`, `20`-seed mean/SD `T*_rsi` & `T*_uniform`, calibration utility before and after refit, active/pruned coordinate counts out of 32 (especially which coordinates `rsi_det` and the 20 RSI seeds zeroed or scaled!), and search wall time.
- Complete held-out 3-study table (`GSM8K`, `ARC-Challenge`, `C4 en`, 128 fresh rows / 16,384 bytes each = 49,152 total scored bytes):
  - Utility `U`, coverage, false-emission rate, and net points for `base_T`, `grad_T`, `uniform_T` (20-seed mean), `rsi_T` (20-seed mean), and `rsi_det` (both at shared `T*_grad` and after refit).
  - Exact paired differences (`rsi_T` & `rsi_det` vs `grad_T`, `uniform_T`, `base_T`), sorted index `[49]` of 2,000 paired row-bootstrap gains, paired seed win counts out of 20 (vs paired `uniform` AND vs `grad_T`), and every safety bound (`false_emission_rate`, `coverage`).
- Complete Post156 Zoo measured replay table (`CAT`, `TURTLE`, positive lineages, vetoes, `supported`/`notSupported`, `accepted`/`rejected` for both `rsi_T` and `rsi_det`).
- Cold-reload exact `max_abs_logit_diff` + adapter file inventory + SHA-256s under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2/`.
- Concise initial SOP-25 / SOP-27 diagnostic observations (coordinate sparsity pattern, `T*_grad` vs refit effect, seed variance, and any edge failures or standout wins) ready for an independent CPU Why-Peel.
