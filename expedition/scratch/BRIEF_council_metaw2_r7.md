# Brief: Blinded Tier-P1 R7 Delta Sign-Off — Meta Wave-2 `--mode chat` Token-Cap & Canary Gate (`run_meta_wave2.py @ f3234268`)

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R7)** on the R7 token-cap & canary-quality-gate delta (`run_meta_wave2.py @ f3234268`, `test_meta_wave2.py @ 1cc66cc5`, `scratch/META_WAVE2_R7_TOKEN_CAP_RECEIPT.md @ 356a975a`) to certify **`CLEAR_FOR_LIVE_SPEND`** vs **`HOLD_FOR_FIX`** before running the R7 5-row `$0.013` live canary + full `5,604`-row Phase-1 (`<=$60.00` worst-case / `~$23–$34` est. actual of expiring `~$93.36` Meta credits; `SOP-11`, `H4` 0-Claude, `$0`, `0` `--live`!).

## Exact R7 Delta Scope to Audit
1. **All 13 `BatchSpec` token caps & `reasoning_effort`:** Verify Track A `low` `4096`, Track B STEM `low` `5120`, all 4 Lean + `wonder_flagship` `6144`, valid Meta enums (`low`/`medium` only), concise prompt adjustments preserve schema/semantics, `MAX_PHASE1_BUDGET_USD = $60.00` (`$30/$30`), worst-case `$57.420879` new / `$57.426094` cumulative `<= $60.00` (with R6 `$0.005215` properly accounted for, `0` double-spend or dropped accounting!).
2. **Fail-Closed `ERR_CANARY_QUALITY_GATE`:** Verify exact integer/Fraction check (`valid_json_count * 5 < total * 4` OR `finish_reason_length_count * 5 > total` -> `RC=1`, `0` float division, handles `total == 0` fail-closed!), verifies `valid_json_count` actually checks schema/JSON parse (not just non-empty text!), and preserves all R5/R6 safety invariants (`in_run_*_by_track`, iterative redaction, read-only canary over verified shards, `state.json` `0600`, `0` secrets).
3. **Regression Hunt:** Check `t30` & all `30/30` tests + `SHA256SUMS` for any newly introduced bug in the R6->R7 diff!

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/metaw2_r7_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, `0` `--live`)
- Confirm exact SHAs (`run_meta_wave2.py @ f3234268`, `test_meta_wave2.py @ 1cc66cc5`).
- Run `3x -I -B` `30/30` `test_meta_wave2.py` (with live `leanchecker --fresh`) + `-O`/`-W error` + `3x -I -B` `--mode chat --dry-run` (`5f7d63c5`).
- Verify `SHA256SUMS` `14/14 OK`, `state.json` `0600` intact, single-path `audit-check --safety-scan PASS` on targets & report, `PYCACHE=0`.

## Deliverables
- Adjudicate every reviewer finding directly against host code.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R7_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_META_WAVE2_R7_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` or `HOLD_FOR_FIX`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
