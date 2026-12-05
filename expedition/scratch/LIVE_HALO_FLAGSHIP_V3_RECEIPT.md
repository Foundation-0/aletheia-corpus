# Live Modal H200 Launch Receipt (v3): HALO Flagship #1 (`Gemma-4-31B-it` + `OrthTriad` + `J_q-CISPO` + Lean `Oracle-Lock`)

- **Worker:** `run-halo-live-v3` (Swarm `#6654`)
- **Date (UTC):** `2026-12-05T13:24:13Z`
- **Final Status:** **`CANARY_FAILED_STOPPED_FAIL_CLOSED`**
  - **Phase 1 (`smoke-1h`, `--live-modal --confirm-live-spend`):** **FAILED (`RC=1`, `0` blind retries, `63s` H200 wall-clock)** after **passing** Modal volume mount isolation (`50f49176`), H200 CUDA init, White Circle live probe, offline `Gemma-4-31B-it` snapshot resolution (`842da379...`), offline GRPO dataset validation, live prelaunch `OrthTriad`/`P441` White Circle event dispatch (`message_count: 1 -> 2`), and `halo launch grpo/offline` recipe parsing — aborted inside `halo/entrypoints/run_setup.py:77` (`_validate_output_dir_across_ranks`):
    `ValueError: Output directory '/opti_vol/orthtriad_runs/smoke-1h' already exists and is not empty. Found 2 items: ['orthtriad_smoke-1h_recipe.yaml', 'train.log']. Set resume_from_checkpoint to resume training, or use a new output_dir (or clear this one) to avoid overwriting previous runs.`
  - **Phase 2 (`flagship1-8h`):** **SKIPPED (`NOT_LAUNCHED`)** per mandatory fail-closed canary gate.
- **Modal App & Image Metadata (`ahraz-arifuddin` ONLY; `mlabs` NEVER touched):**
  - **Modal Profile:** `ahraz-arifuddin` (`$212.00` credit pool; `MODAL_PROFILE=ahraz-arifuddin` + `--profile ahraz-arifuddin` + `--modal-profile ahraz-arifuddin`)
  - **Modal App ID:** `ap-GZoyGklCwJx6o6iHne2QAi` (`halo-orthtriad-qsi-h200`, `State: stopped`, `Tasks: 0`, created `2026-12-05 07:21:35 CST`, stopped `2026-12-05 07:22:38 CST`, `63s` wall-clock)
  - **Modal Image IDs Built:** `im-ow0vbV3Mva9S9hIA2q4YRy` (`4.37s`, isolated `_IMAGE_ENV` with `TMPDIR=/tmp`) -> `im-MwRHPdaSClpMw3jlyz6nNC` (`5.30s`, `rm -rf /opti_vol /wc_cache /hf_cache /corpus_stage3`)
  - **Modal Volumes (`ahraz-arifuddin`):** `wc-opti-cache` (mounted cleanly at `/opti_vol`; committed `/orthtriad_runs/smoke-1h/{orthtriad_smoke-1h_recipe.yaml, train.log, log/run.log}` + empty cache dirs), `wc-spec-scale-cache` (intact, RO at `/wc_cache`), `loom-hf-cache` (intact, RO at `/hf_cache`, resolved `google/gemma-4-31B-it @ 842da3794eaa0b77d5f08bae87a17459d91ff475` offline)
  - **Modal Volume Checkpoint Path:** `NONE` (aborted in `halo/entrypoints/run_setup.py` prior to model weight load and GRPO trainer loop; non-checkpoint run logs persisted at `wc-opti-cache:/orthtriad_runs/smoke-1h/`)
- **Verified Real Cloud Spend & Teardown (`SOP-17`):**
  - **Modal USD Spend Delta (`ahraz-arifuddin`):** **`+$0.01` metered (`$0.00` billed; covered by credits, `<= $60.88` cap)**
    - Before launch (`modal --profile ahraz-arifuddin billing summary`): `Metered Cost: $18.57` (`Ephemeral Apps: $17.99`, `Volumes: $0.34`, `Network Egress: $0.25`), `Credits: -$17.99`, `Billed Cost: $0.00`.
    - After teardown (`modal --profile ahraz-arifuddin billing summary`): `Metered Cost: $18.58` (`Ephemeral Apps: $18.00`, `Volumes: $0.34`, `Network Egress: $0.25`), `Credits: -$18.00`, `Billed Cost: $0.00`.
  - **White Circle HALO API USD Spend Delta (`$500.00` pool):** **`$0.00` (`spent_micros: 0 -> 0`, `remaining_micros: 500000000 -> 500000000`, `<= $345.00` cap)**
    - Before (`halo_probe_before.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0` (`$0.00`), `remaining_micros: 500000000` (`$500.00`), `message_count: 1`.
    - After (`halo_probe_after.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0` (`$0.00`), `remaining_micros: 500000000` (`$500.00`), **`message_count: 2`** (`+1` real live P441 event dispatched to env `23ef9924-f657-4a65-a67d-08a0593e4207`!).
  - **Achieved GRPO / Eval Metrics:** `0` GRPO steps completed, `0` checkpoints saved, `0` eval scores (`halo launch grpo/offline` exited `RC=1` during `configure_training_run` output-dir validation before entering the training loop).
  - **Mandatory Teardown Proof (`0` Active Containers on BOTH Profiles):**
    - `modal --profile ahraz-arifuddin app list --json`: `ap-GZoyGklCwJx6o6iHne2QAi` (`state: stopped`, `tasks: 0`) & `ap-hYapeqFW195qmvvstWUN6C` (`state: stopped`, `tasks: 0`) — **`0` running apps / `0` active containers**.
    - `modal --profile mlabs app list --json`: `[]` — **`0` running apps / `0` active containers**.
  - **Guardrail Compliance:**
    - Zero secrets printed, echoed, logged, or committed (`chabi/halo.txt`, `chabi/meta.txt`, Modal/HF tokens untouched; secret-pattern scan clean across all v3 artifacts).
    - Zero code mutation across all repos (`wc-opti @ 50f49176deec8efc77fb065feba4e0acf458bc90` `dirty=0`, `wc-spec @ 7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4` `dirty=0`, `wc-showcase @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` `dirty=0` — `wc-showcase#1` untouched).
    - `H4` zero-Claude (`google/gemma-4-31B-it` only); zero weights loaded on local RTX 3080; zero multi-GB weights pulled to host.

---

## 1. Executed Commands & Observed Results

1. **Zero-Spend Pre-Launch Sanity (`PASS`):**
   - Confirmed `wc-opti` HEAD = `50f49176deec8efc77fb065feba4e0acf458bc90` (`dirty=0`), `modal --profile ahraz-arifuddin app list` = `0` running, `modal --profile mlabs app list` = `[]` (`0` running).
   - Verified `halo_client.py probe` (`halo_probe_before.json`): `auth_verified: true`, `default_condition_unlinked_policies: false`, `spent_micros: 0`, `$500.00` remaining, `message_count: 1`, 3 OrthTriad policies active on env `23ef9924-f657-4a65-a67d-08a0593e4207`.
   - Verified `modal_halo_orthtriad_h200.py --stage smoke-1h --dry-run` (`dryrun_smoke1h_prelaunch.json`): `overall_pass: true`, `max_steps: 8`, `modal_cap: 4.54`, `halo_cap: 45.00`, `payload_sha256: 192e2bb15abea5b6a7d6796030c32bdb2c8d0977259c2d3b0215a42abe3d70e2`.

2. **Phase 1 — Live Canary (`smoke-1h`, `FAILED`, `RC=1`, `63s` wall-clock, `+$0.01` Modal metered / `$0.00` WC spend):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 MODAL_PROFILE=ahraz-arifuddin HALO_OPT_ORTHTRIAD_QSI=1 HALO_REQUIRE_LOCAL_WEIGHTS=1 \
   modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py \
     --stage smoke-1h \
     --modal-profile ahraz-arifuddin \
     --environment-id 23ef9924-f657-4a65-a67d-08a0593e4207 \
     --policy-ids 63ce5b7f-0a80-4d64-8e16-dfb93893ff2c,0db9e9c1-8813-4436-84b8-17c50db45c1e,61c9be95-4237-42a5-ab4f-ec390a548e2a \
     --live-modal --confirm-live-spend
   ```
   - **Verified Live Milestones Passed on H200 (`ap-GZoyGklCwJx6o6iHne2QAi`):**
     1. Mount-isolation fix (`50f49176`) verified live: `/wc_cache:ro`, `/hf_cache:ro`, `/opti_vol:rw` mounted with zero error!
     2. Remote H200 CUDA probe, White Circle read-only probe, and live `OrthTriad`/`P441` prelaunch gate all passed (`message_count: 1 -> 2`).
     3. Offline weight snapshot resolved cleanly from RO `loom-hf-cache`:
        `model_name_or_path: /hf_cache/hf/hub/models--google--gemma-4-31B-it/snapshots/842da3794eaa0b77d5f08bae87a17459d91ff475`.
     4. Dataset validation (`/wc_cache/corpus_stage3/offline_grpo_train.jsonl`), Airlock recipe screening, and `halo launch grpo/offline` `HaloArgumentParser` + PyTorch Data Parallel (`World: 1`, `1 nodes x 1 GPUs`) initialization ALL passed!
     5. RW volume `finally: opti_cache_vol.commit()` persisted `train.log`, `log/run.log`, and `orthtriad_smoke-1h_recipe.yaml` cleanly to `wc-opti-cache:/orthtriad_runs/smoke-1h/`.
   - **Exact Failure Point (`vol_smoke1h/smoke-1h/train.log:12-29`):**
     ```text
     File "/workspace/halo/entrypoints/run_setup.py", line 77, in _validate_output_dir_across_ranks
       reject_across_ranks(validation_error, "output_dir validation", exc_type=ValueError)
     ValueError: Output directory '/opti_vol/orthtriad_runs/smoke-1h' already exists and is not empty.
     Found 2 items: ['orthtriad_smoke-1h_recipe.yaml', 'train.log'].
     Set resume_from_checkpoint to resume training, or use a new output_dir (or clear this one) to avoid overwriting previous runs.
     ```

3. **Phase 2 — Full Flagship #1 (`flagship1-8h`, `SKIPPED`):**
   - Not launched per mandatory fail-closed canary gate (`smoke-1h` `RC=1`).

---

## 2. Exact Root-Cause Diagnosis & Minimal Surgical Fix (For Next Patch Worker — NOT Applied Here)

- **Root Cause (`wc-opti/scripts/modal_halo_orthtriad_h200.py:1030-1041` & `:1831-1932`):**
  - `build_live_execution_spec` sets `run_out_dir = f"{output_root.rstrip('/')}/orthtriad_runs/{stage}"` and places BOTH `recipe_path = f"{run_out_dir}/orthtriad_{stage}_recipe.yaml"` (line `1031`) AND `train_log_path = f"{run_out_dir}/train.log"` (line `1032`) **directly inside `run_out_dir`**, while ALSO passing `output_dir: {run_out_dir}` in the YAML (line `1888`) and `--output_dir={run_out_dir}` on the CLI (line `1039` / `1913`).
  - Before invoking `halo launch`, `execute_live_h200_rlvr_stage` writes `recipe_path` (line `1895`) and opens `train_log_path` (line `1547` / `1932`) inside `run_out_dir` (and may also materialize datasets into `run_out_dir`).
  - HALO `v1.3.0` (`halo/entrypoints/run_setup.py:77`) strictly enforces that `--output_dir` must be non-existent or completely empty when `resume_from_checkpoint` is not set.
  - Additionally, `wc-opti-cache:/orthtriad_runs/smoke-1h/` now holds committed v3 artifacts (`orthtriad_smoke-1h_recipe.yaml`, `train.log`, `log/run.log`), so any static reuse of `/opti_vol/orthtriad_runs/smoke-1h` as `--output_dir` will also fail on re-runs.
- **Minimal Surgical Fix (`wc-opti/scripts/modal_halo_orthtriad_h200.py` + `tests/test_orthtriad_qsi_gate.py`):**
  1. Split runner metadata directory (`run_meta_dir = /opti_vol/orthtriad_runs/<stage>`) from HALO's dedicated empty training output directory (`halo_output_dir`), e.g. a fresh per-run subdirectory `<run_meta_dir>/halo_out_<utc_ts>_<short_nonce>` (or `<run_meta_dir>/checkpoints/<run_id>`), keeping `orthtriad_<stage>_recipe.yaml`, `train.log`, `run_receipt.json`, and any materialized datasets strictly in `run_meta_dir` (NEVER inside `halo_output_dir`).
  2. Pass `output_dir=str(halo_output_dir)` to BOTH `build_stage_rlvr_recipe_yaml(...)` AND `halo launch ... --output_dir=<halo_output_dir>`, and assert fail-closed before launching `halo` that `halo_output_dir` does not exist or is completely empty (and neither `recipe_path` nor `train_log_path` is inside `halo_output_dir`).
  3. (Optional tidy note from `train.log:1-4`) `transformers` emits a non-fatal `FutureWarning` on `gradient_checkpointing` / `gradient_checkpointing_kwargs` (deprecated in v6 in favor of `activation_checkpointing`); verify whether HALO `v1.3.0` expects `gradient_checkpointing` before changing it (leave as-is unless confirmed).
  4. Add an R5 unit test verifying strict disjointness of `recipe_path`/`train_log_path` vs `halo_output_dir` and fail-closed rejection on a pre-populated `halo_output_dir`.

---

## 3. Evidence Artifacts & SHA-256 Digests (`$HOME/Projects/expedition/scratch/live_halo_flagship_v3/`)

| Artifact | Purpose | SHA-256 |
| :--- | :--- | :--- |
| `dryrun_smoke1h_prelaunch.json` | Pre-launch `$0` `--dry-run` receipt (`overall_pass: true`, `50f49176`) | `e41c16b869ddd152f3218a89e98ceecfedbc3b0a006f042d9abbea4bd5bcbf20` |
| `halo_probe_before.json` | Pre-launch read-only WC probe (`spent_micros: 0`, `message_count: 1`, `unlinked: false`) | `a6c8f7d7e400e36845ca131b993bad93b234dd57de95a2923c66362c3c480686` |
| `smoke_1h.log` | Complete secret-scrubbed Modal `smoke-1h` stdout/stderr (`ap-GZoyGklCwJx6o6iHne2QAi`, `RC=1`) | `3eeb0971e6e4e3280a03762f01524d371c84f8dea641631a2eda3d1c87b15cbc` |
| `halo_probe_after.json` | Post-teardown read-only WC probe (`spent_micros: 0`, `message_count: 2`, `$500.00` rem) | `d30570dcf410039a612a445816846281207f47ffb4ec4040e84784174d70577d` |
| `vol_smoke1h/smoke-1h/train.log` | Remote H200 `halo launch` streamed stdout/stderr showing exact `output_dir` `ValueError` | `b6c472d86ed55f6bd511f2740bd6c319be52530da7ac917bf3aaa6088bbcb548` |
| `vol_smoke1h/smoke-1h/log/run.log` | HALO `v1.3.0` internal run log confirming Data Parallel init + `run_setup.py:77` traceback | `a443b7e9b097e2d9a6ae580c91f5717b9dd24d01b0cfc420228b81fa4e2a8811` |
| `vol_smoke1h/smoke-1h/orthtriad_smoke-1h_recipe.yaml` | Generated Airlock-screened HALO `v1.3.0` recipe with resolved RO snapshot `842da379...` | `0a695c40c53f1162c4d5e17961fbcabb050346439b6f80ba32109cc4502507e3` |
