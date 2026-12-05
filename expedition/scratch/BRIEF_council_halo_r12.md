# Brief: Blinded Tier-P1 R12 Delta Sign-Off — `wc-opti @ aedca34c` (`1 P0 + 3 P1 + 7 P2` Closure)

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R12)** on `Foundation-0/wc-opti @ aedca34c86320ad1a3be09c00c5a252e4cdb802e` (`feat/orthtriad-qsi-gate-p441`, `scratch/HALO_R12_FIX_RECEIPT.md @ 4d534d72`, plus `AUDIT_HALO_R11_DEC05.md`) to certify **`CLEAR_FOR_LIVE_SPEND`** vs **`HOLD_FOR_FIX`** before running live batched H200 Base-vs-LoRA 3-policy WC evals and Modal->HF `private=True` LoRA uploads (`SOP-11`, `H4` 0-Claude, `$0`, `0` live cloud calls!).

## Exact R11 Closures to Verify
1. **`P0-1` (`modal_halo_hf_upload.py`):** Verify container-path `base_model_name_or_path` (`/hf_cache/...`, `/opti_vol/...`) validation against target family/ID/slug/rev (`ERR_LORA_CHECKPOINT_TARGET_MISMATCH`), rewrite to canonical HF repo ID + rev, stripping `name_or_path`, re-sealing + verifying staged config, and passing leak check cleanly!
2. **`P1-1` (`modal_halo_eval_h200.py`, `eval_orthtriad_wc.py`):** Verify fail-closed (`ERR_MISSING_STOP_META`) pre-WC & pre-`COMPLETED_LIVE_EVAL` whenever `--max-truncation-rate` is set and `per_item_generation_meta` is missing/incomplete or `truncation_gate_enforced != True`.
3. **`P1-2` & `P1-3`:** Verify `checkpoint-<N>` vs `trainer_state.json`, omission of default metrics on custom checkpoints, `--eval-summary-json` wiring, and realistic `/hf_cache/` & `/opti_vol/` + negative unit test fixtures.
4. **`P2-1/2/4/5/6/7/10` & Regression Hunt:** Check `_UPLOAD_SECRETS` preflight, Muse `<|eom|>` drop, `truncation_side="left"`, `gpu_meta` telemetry sync, trailing-pad strip, post-score wallcap report persist, and BPE ID-regex skip; hunt for any newly introduced regressions!

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/halo_r12_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, `0` live cloud calls)
- Confirm `wc-opti` HEAD == `aedca34c86320ad1a3be09c00c5a252e4cdb802e` (`dirty=0`, `0` `halo-private` tracked, `WEIGHTS=0`, `PYCACHE=0`).
- Run `3x -I -B` full `wc-opti` unittest (`44/44 OK`) + `-O`/`-W error` (`44/44 OK`) + `5/5` dry-runs `3x` deterministic.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on modified scripts and your R12 report.

## Deliverables
- Adjudicate every reviewer finding directly against host code.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_R12_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_HALO_R12_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` or `HOLD_FOR_FIX`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
