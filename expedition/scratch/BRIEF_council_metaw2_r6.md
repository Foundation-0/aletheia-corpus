# Brief: Blinded Tier-P1 R6 Delta Audit — Meta Wave-2 `--mode chat` (`run_meta_wave2.py` Pre-Live-Spend Gate)

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R6)** on the R5-closed Meta Wave-2 `--mode chat` runner (`run_meta_wave2.py @ ba3d22ae`, `test_meta_wave2.py @ 79a6c097`, `scratch/META_WAVE2_CHAT_PIVOT_RECEIPT.md @ 1c6c2b84`) to decide **`CLEAR_FOR_LIVE_SPEND`** vs **`HOLD_FOR_FIX`** before spending `$26.97 <= $28.00` of expiring Meta credits (`SOP-11`, `H4` 0-Claude, `$0`, `0` `--live` calls!).

## R5 Closures to Verify Under Microscope (from `AUDIT_META_WAVE2_R5_DEC05.md`)
1. **`P0-1` (Multi-shard same-track resume self-rejection):** Verify `in_run_{hashes,rids}_by_track` + `_extract_accepted_dedup_sets` in BOTH `execute_live_chat` and `execute_live_batches` prevent self-poisoning/unlinking on resume while STILL blocking genuine cross-shard duplicates (`t26`).
2. **`P1-1` (Deep JSON `RecursionError` & post-200 ambiguous billing):** Verify iterative explicit-stack `_redact_json_values` (`depth=1500/2000`) cannot overflow the Python stack, and verify fail-closed `ERR_CHAT_PERSIST_AMBIGUOUS` tombstone on ANY post-200 persistence/redaction exception (`t27`).
3. **`P1-2` (Canary-over-verified overwrite):** Verify read-only canary over `already_verified_on_disk` preserves `state.json` verified status, canonical `_verified.jsonl`, and sibling dedup (`t28`).
4. **`P1-3` (Non-Lean re-run wiping `victory_audit`):** Verify `_status_meets_or_exceeds_target` + `_verified_output_intact` preserve `verified_lean_*` / `victory_audit` on non-Lean re-runs while still allowing upgrades (`t29`).
5. **`P2-2/3/4` & Regression Hunt:** Check `pool.submit` reserve / `main()` redacted JSON / stale canary cleanup, AND hunt for ANY newly introduced concurrency, file-lock, budget-cap (`$28.00`), rate-limit, secret-redaction, or state-corruption bugs in the R5 diff!

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage a clean read-only snapshot in `$HOME/.cache/aletheia-snaps/metaw2_r6_audit/` (include `run_meta_wave2.py`, `test_meta_wave2.py`, `META_WAVE2_CHAT_PIVOT_RECEIPT.md`, and `AUDIT_META_WAVE2_R5_DEC05.md` with ZERO model/vendor/CLI names in prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (ZERO `--live` calls, `$0`)
- Confirm exact SHAs: `run_meta_wave2.py` (`ba3d22ae`), `test_meta_wave2.py` (`79a6c097`).
- Run `3x -I -B` `test_meta_wave2.py` (including live `leanchecker` tests) -> confirm `29/29` bit-exact deterministic (`0` stderr).
- Run `3x -I -B` `run_meta_wave2.py --mode chat --dry-run` -> confirm `5,604` rows, `$26.969704 <= $28.00`, bit-exact deterministic!
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on `run_meta_wave2.py`, `test_meta_wave2.py`, and your R6 report.
- Confirm `PYCACHE=0`, `0` secrets printed, `state.json` untouched (`0600`), `SHA256SUMS` intact.

## Deliverables
- Adjudicate every reviewer finding directly against host code (promote real `P0`/`P1`, refute false positives with line-level proof).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R6_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_META_WAVE2_R6_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` or `HOLD_FOR_FIX`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
