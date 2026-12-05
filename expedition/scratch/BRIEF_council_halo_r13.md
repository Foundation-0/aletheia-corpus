# Brief: Blinded Tier-P1 R13 Delta Sign-Off — `wc-opti @ bf156408` (`3/3 P1` in `modal_halo_hf_upload.py` + Tests ONLY)

## Objective
Run an ultra-fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R13)** on ONLY the 2 modified files in `Foundation-0/wc-opti @ bf156408` (`scripts/modal_halo_hf_upload.py @ 0ae385e9`, `tests/test_halo_batched_eval_and_hf_upload.py @ 3475dda5`, `scratch/HALO_R13_FIX_RECEIPT.md @ 9f6013eb`, plus `AUDIT_HALO_R12_DEC05.md`) — confirming `modal_halo_eval_h200.py @ d976bdff` and `eval_orthtriad_wc.py @ 9148d234` remained 100% untouched — to certify **`CLEAR_FOR_LIVE_SPEND`** vs **`HOLD_FOR_FIX`** (`SOP-11`, `H4` 0-Claude, `$0`, `0` live cloud calls!).

## Exact 3 P1 Closures to Verify
1. **`P1-1`:** Loose `else:` fallback removed; strict `v1` schema fields/types + `overall_pass is True` + `payload_sha256` enforced; `sanitized_eval_summary` passed cleanly to `generate_apros_lora_readme` (no re-sanitization via `else:`).
2. **`P1-2`:** Reserved `metrics_provenance`/`heldout_eval_status` rejected and `explicit_training_metrics_override` cleanly enforced (zero `audited_default_run` spoofing).
3. **`P1-3`:** Full negative/positive tests covering non-`v1`/`overall_pass: False`/wrong-target override, spoofing attempt, and 40-hex/non-40-hex revision checks.

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/halo_r13_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, `0` live cloud calls)
- Confirm `wc-opti` HEAD == `bf156408...` (`dirty=0`, `modal_halo_eval_h200.py @ d976bdff`, `eval_orthtriad_wc.py @ 9148d234`, `0` `halo-private` tracked, `WEIGHTS=0`, `PYCACHE=0`).
- Run `3x -I -B` `45/45 OK` + `-O`/`-W error` `45/45 OK` + `5/5` dry-runs `3x` exact + `5/5` negative CLIs `rc=1`.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on `modal_halo_hf_upload.py`, test file, and your R13 report.

## Deliverables
- Adjudicate every reviewer finding directly against host code.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_R13_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_HALO_R13_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` or `HOLD_FOR_FIX`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
