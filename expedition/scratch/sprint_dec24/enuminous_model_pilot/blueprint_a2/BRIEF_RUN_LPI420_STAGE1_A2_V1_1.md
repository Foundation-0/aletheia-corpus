# LPI-420 Blueprint A2 v1.1 — Undefined-Symbol Fix (`validate_peak` + Full Static Audit) & Live RTX 3080 Laptop GPU Execution

## Context & Strict Rules
- Blueprint A2 v1.0 failed after 34.654 s before calibration/search/held-out scoring with `NameError: name 'validate_peak' is not defined` at `pilot_a2_stage1.py:644` (pure T1 prototype friction inside a CUDA-only branch never reached by CPU `--dry-run`).
- **Immutability of v1.0:** Do NOT edit, overwrite, or delete ANY Blueprint A2 v1.0 frozen file (`stage1_a2.json`, `pilot_a2_stage1.py`, `zoo_replay_a2.py`, `RSI_LICENSE.txt`, `SHA256SUMS_A2`, `checks/`, `checks_gpu/`).
- **Zero Claude / H4 strict.** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1` and `PYTHONDONTWRITEBYTECODE=1`.
- **WEIGHTS=0 in `expedition/`:** ALL binary/adapter/feature/receipt outputs for v1.1 MUST go under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/` (clean separate dir; leave v1.0's `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2/decision.json` untouched!).

## Required Reading (On Disk)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/checks_gpu/stage1_error.log`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/BLUEPRINT_A2_SCAFFOLD_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/BRIEF_RUN_LPI420_STAGE1_A2.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/pilot_a2_stage1.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/stage1_a2.json`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/zoo_replay_a2.py`

## Step 1: Log T1 Peel, Create v1.1 & Run Full Static + CUDA-Branch Audit BEFORE GPU Launch
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/SOP27_WHY_PEEL_STAGE1_A2_V1_0_NAMEERROR.md` (concise T1 peel documenting `NameError: name 'validate_peak' is not defined` at `pilot_a2_stage1.py:644`, confirming zero calibration/held-out scoring happened, and noting the systemic fix: static undefined-name & call-signature check across ALL GPU-only functions prior to freezing).
2. Create `stage1_a2_v1_1.json` as an exact copy of `stage1_a2.json` with ONLY the output directory updated to `"[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1"` (and version tag `v1_1` if present). ZERO changes to model, seeds, 128-row partitions, rank-32 adapter, 20 paired seeds, 256 proposals, deterministic `rsi_det`, temperature grid, thresholds, or Post156 Zoo rules!
3. Create `pilot_a2_stage1_v1_1.py` (pointing default config to `stage1_a2_v1_1.json`) and `zoo_replay_a2_v1_1.py` (pointing to `stage1_a2_v1_1.json` / `LPI-420-qwen-rsi-a2-v1_1`).
4. **SYSTEMIC STATIC + BRANCH AUDIT (MANDATORY BEFORE FREEZING):**
   - Fix `validate_peak` (check what function name was intended — e.g. `check_peak` / `validate_peak_vram` / inline helper — and inspect EVERY function and EVERY CUDA-only branch in `pilot_a2_stage1_v1_1.py` and `zoo_replay_a2_v1_1.py`!).
   - Run an AST undefined-name / scope / bare-assert check (or `ruff`/`pyflakes` if installed, plus a custom AST symbol-resolution script in `checks_gpu_v1_1/` verifying EVERY `ast.Name(ctx=Load)` in EVERY function including CUDA workers resolves to a defined local, parameter, global, import, or Python builtin, and EVERY internal function call matches the callee's parameter signature!).
   - Also check for any stdout pollution hazard (like Transformers printing `[ERROR]` or warnings to stdout before JSON when spawning child subprocesses — remember Blueprint C v1.1's `JSONDecodeError`! Ensure child JSON receipts are written to a file path or delimited/stderr-safe so `json.loads` can NEVER be broken by library stdout chatter!).
   - Run R4 3-flag parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `pilot_a2_stage1_v1_1.py --dry-run` AND `zoo_replay_a2_v1_1.py --fixtures` (with `CUDA_VISIBLE_DEVICES=""`) and verify byte-identical 3/3 PASS!
5. Freeze `SHA256SUMS_A2_v1_1` (`sha256sum -c SHA256SUMS_A2_v1_1` PASS 100%) and append the Blueprint A2 v1.1 SHA-256 preregistration line to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` BEFORE GPU launch (verify with `grep -F -- <sha>`!).

## Step 2: Live RTX 3080 Laptop GPU Execution + External NVML Telemetry
1. Store all v1.1 run logs, NVML trace (`nvml_trace.csv`), static check receipts, cold reload check, and offline Zoo replay output in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/checks_gpu_v1_1/`.
2. Confirm `nvidia-smi` shows GPU idle (`< 300 MiB`), start a 1-second background `nvidia-smi` NVML sampler (cleanly killed via `trap`), and execute:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2 &&
   time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_a2_stage1_v1_1.py --stage1
   ```
3. Immediately after completion, run:
   - Offline CPU measured Zoo replay (`CUDA_VISIBLE_DEVICES="" ... zoo_replay_a2_v1_1.py --measured`) and verify exact match with runner decision.
   - Fresh-subprocess cold reload verification of `rsi_det.safetensors` (and `rsi_seed0`, `uniform_seed0`, `grad_T`, `base_T`) from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/`, reporting exact `max_abs_logit_diff` (`<= 1e-5` required).
   - `sha256sum -c SHA256SUMS_A2_v1_1` STILL 100% PASS.
   - GPU teardown check (`nvidia-smi` `< 50 MiB`, `0` stray python processes) and `WEIGHTS=0` new weight files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
   - SHA-256 digests of all saved `.safetensors` files under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/`.

## Step 3: Write Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a2/ASTRA_LPI420_STAGE1_A2_V1_1_REPORT.md` starting on line 1 with:
`# VERDICT: PROMOTE_TO_STAGE2` OR `# VERDICT: KILLED_STAGE1`
strictly per the preregistered all-gates rule (zero post-hoc moving of goalposts!).
Include every table specified in `BRIEF_RUN_LPI420_STAGE1_A2.md`:
- v1.1 preregistration SHA-256s + static AST audit PASS + R4 3/3 + NVML power/energy/peak-VRAM/wall-time + GPU teardown + `WEIGHTS=0`.
- Calibration table: `T*_base`, `T*_grad`, `T*_rsi_det`, 20-seed mean/SD `T*_rsi` & `T*_uniform`, utility before & after refit, active/pruned coordinate counts out of 32 (exact indices pruned/scaled by `rsi_det` and frequency across the 20 RSI seeds!).
- Held-out 3-study table (`GSM8K`, `ARC-Challenge`, `C4 en`, 128 fresh rows / 16,384 bytes each = 49,152 scored bytes): `U`, coverage, false-emission rate, net points for `base_T`, `grad_T`, `uniform_T` (20-seed mean), `rsi_T` (20-seed mean), `rsi_det` (at shared `T*_grad` and after refit), paired deltas, sorted `[49]` 2,000-resample row-bootstrap bounds, paired seed win counts out of 20 (vs paired `uniform` AND vs `grad_T`), safety bounds (`false_emission_rate`, `coverage`).
- Post156 Zoo measured replay table (`CAT`, `TURTLE`, positive lineages, vetoes, `supported`/`notSupported`, `accepted`/`rejected` for BOTH `rsi_T` and `rsi_det`).
- Cold reload `max_abs_logit_diff` + adapter SHA-256 inventory under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/`.
- Initial SOP-25 / SOP-27 diagnostic observations ready for independent CPU Why-Peel (and if `PROMOTE_TO_STAGE2`, readiness notes for cross-family host-GPU blinded audit & public HF `ahrazzle/...` release!).
