# Task: Execute Live RTX 3080 Stage-1 GPU Run for `LPI-420` Blueprint E (`Qwen2.5-1.5B-Instruct-RSI-Zoo`, Intact 28L)

## Objective & Strict Rules
- Execute the locked, offline-preflighted **Blueprint E** (`Qwen2.5-1.5B-Instruct-RSI-Zoo`, intact 28 layers, vanilla `trust_remote_code=False`, zero extra params/latency) live RTX 3080 run (`Stage 0 -> Stage 1 -> Stage 2 -> Export -> Offline CPU Post156 Zoo Replay`).
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e`
- **NEVER edit or weaken the locked protocol (`stage1_e.json`, `partitions_e.json.gz`, `pilot_e_stage1.py`, `zoo_replay_e.py`, or any `SHA256SUMS_E` file) before or during execution.** If any genuine runtime/OOM/code bug stops execution, STOP cleanly, record exact diagnostics, and report `# VERDICT: BLOCKED` — do NOT silently mutate preregistered gates or thresholds.
- **Keep `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.** All adapters, checkpoints, evidence JSONs, and exported vanilla safetensors MUST remain strictly under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`.
- **Strict environment:** `PYTHONDONTWRITEBYTECODE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1`, zero `__pycache__` anywhere under `blueprint_e/`.
- **Strict Host Guard (`K-06`):** Wrap the live GPU execution with:
  ```bash
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3660 -- \
    env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 \
    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_e_stage1.py --run --timeout 3600
  ```

## Exact Execution Sequence

### Step 1: Verify Pre-Flight Integrity & Confirm Preregistration BEFORE First GPU Call (SOP-12)
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e`, run:
   - `sha256sum -c SHA256SUMS_E` (must be 20/20 OK).
   - Confirm exact file SHA-256 pins from `SHA256SUMS_E`:
     - `stage1_e.json` = `787e99388c02011c2d480abc1ec418cb0b5babbc607ebb75ca3a13b503e6030d`
     - `pilot_e_stage1.py` = `1eb05257078cae65292b0d87ec6778acbbf54ee7f9e0d7bd7ca54ce54b901e5d`
     - `partitions_e.json.gz` = `13c980f30bff3c71472ec028200f13460820210ff6002f40df9ac35043f4c59e`
     - `zoo_replay_e.py` = `8b2ecab58246854d10e4c5a5cd315c60352e2aab68f2572d680b872a2d78611f`
   - Compute concat SHA-256: `cat stage1_e.json pilot_e_stage1.py | sha256sum`
2. Verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` already has the preregistration entry (around lines 11725–11803) matching the exact file SHA-256s above and `cat stage1_e.json pilot_e_stage1.py` concat SHA-256 (if any pin or gate threshold is missing, append a concise live-launch preregistration note BEFORE launching the first GPU call). Then proceed immediately to Step 2!

### Step 2: Run Guarded Live RTX 3080 Execution (`Stage 0 -> Stage 1 -> Stage 2 -> Export`)
1. Check `nvidia-smi` shows GPU idle (`<300 MiB`) and `MemAvailable >= 12 GiB` before launch.
2. Execute the guarded command above (`pilot_e_stage1.py --run --timeout 3600`).
3. If `pilot_e_stage1.py` cleanly hits its internal 3600s checkpoint boundary mid-Stage 2 with all prior checkpoints intact, note the exact checkpoint state cleanly (do NOT run past the worker timeout; report exact progress and resume status). If it completes all stages cleanly, proceed to Step 3!

### Step 3: Isolated Offline CPU Replay & Post-Run Hygiene Checks
1. Verify GPU teardown: run `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` confirming `< 50 MiB` VRAM used after process exit.
2. Run the exact isolated offline CPU Post156 Zoo replay from `blueprint_e/`:
   ```bash
   CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay_e.py --measured
   ```
   Confirm byte-identical verdict / SHA-256 reproduction against the published decision JSON under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`.
3. Verify zero new weights or `__pycache__` were dropped in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/` (`find . -name __pycache__` empty, `sha256sum -c SHA256SUMS_E` still 20/20 OK).
4. Append the final measured **Stage-1 E Outcome Receipt** (verdict, key held-out metrics, NVML power/energy, `evidence_e.json` & replay decision SHA-256s, exported model dir SHA-256 if promoted/exported) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

## Required Deliverable
Write a comprehensive, exact, zero-fluff scientific & operational report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/ASTRA_LPI420_STAGE1_E_REPORT.md`

**Line 1 MUST be the exact measured verdict:**
- `# VERDICT: PROMOTE_TO_STAGE2` (ONLY if ALL preregistered promotion gates pass strictly AND `zoo_replay_e.py --measured` reproduces the verdict byte-identically!)
- `# VERDICT: KILLED_STAGE1` (if any preregistered promotion/kill gate fails cleanly)
- `# VERDICT: CHECKPOINT_RESUME_NEEDED` (if Stage 0/1/2 cleanly checkpointed at the 3600s boundary without failure)
- `# VERDICT: BLOCKED` (if an unexpected error prevented completion)

Include in the report:
1. Preregistration SHA-256 receipt (`stage1_e.json`, `pilot_e_stage1.py`, concat SHA-256, `AUDIT_LOG.md` line reference).
2. Stage-by-stage wall-clock runtime, peak VRAM (`MiB`), NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + scope disclaimer), and exit VRAM check.
3. Full held-out Stage-2 comparison table across ALL 17 NLL/KL arms and ALL 7 greedy generation arms (`teacher_28l`, `joint_lora`, `uniform_merge`, `global_3param`, `gain_shuffle_null`, `rsi_det_28l`, `rsi_best_seed_28l`, plus `Rotation` orthogonalized vs raw ablation and 5-seed `rsi` vs 5-seed `uniform_search` statistics!).
4. Exact per-domain scores: `GSM8K` (exact match /150), `AI2-ARC` (exact /150), `MBPP` (sandboxed executable pass /150), `C4+WikiText` held-out NLL & KL (96 windows), and 6-prompt `apply_chat_template` rubric + representative outputs!
5. Exact gate-by-gate scorecard against `stage1_e.json` + exact Post156 Zoo (`CAT`/`TURTLE`/lineage) replay match (`zoo_replay_e.py --measured`).
6. Exported vanilla model verification (`trust_remote_code=False`, cold-reload max abs logit diff, exact safetensors path & SHA-256 under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`).
7. Honest Law-4 scope, anomalies, and immediate next-step recommendations for cross-family Why-Peel.
