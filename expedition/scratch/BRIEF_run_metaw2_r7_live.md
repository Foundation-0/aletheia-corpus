# Brief: LIVE Execution — Meta Wave-2 R7 `--mode chat` Phase-1 (`run_meta_wave2.py @ f3234268`, `CLEAR_FOR_LIVE_SPEND`)

## Context & Authorization
- **PI explicitly greenlit** productive consumption of expiring `~$93.36` Meta credits (`$HOME/Documents/aletheia/setup/chabi/meta.txt`, `0600`, expires `2026-12-09 15:00 PST`) via R7-certified `run_meta_wave2.py @ f3234268` (`CLEAR_FOR_LIVE_SPEND`, `0 P0 | 0 P1`, both reviewers unanimous!).
- **DO NOT edit `run_meta_wave2.py` or `test_meta_wave2.py`!** Execute the exact R7-certified SHA (`f32342687d691f2d688673df7ad6cc6b348f15e94cbea829c240910f6ae03fc8`).

## Hard Guardrails
- **ZERO secret printing/logging:** Never echo, print, or write any token/key from `meta.txt` into stdout, logs, receipts, or board posts.
- **Canary-First Gate (Fail-Closed, Built-In `ERR_CANARY_QUALITY_GATE`):**
  1. Verify exact SHA `run_meta_wave2.py` == `f3234268...` and `SHA256SUMS` `14/14 OK`.
  2. Run the **5-row R7 live canary** (`--mode chat --live` canary command matching `META_WAVE2_R7_TOKEN_CAP_RECEIPT.md`, worst-case `$0.013259`).
  3. Confirm `RC=0`, `valid_json_count >= 4/5`, `finish_reason_length_count <= 1/5`, `state.json` `0600`, exact USD spent, `0` unexpected errors. **ABORT immediately if canary fails `ERR_CANARY_QUALITY_GATE` or errors!**
  4. **If canary PASSES cleanly (`>=4/5` valid JSON):** IMMEDIATELY launch the **FULL `5,604`-row (`13` shards: `3,192` Track A + `2,412` Track B) Phase-1 `--mode chat --live`** run (hard budget ceiling `$60.00`, est. actual `$23–$34`) WITH Lean `4.36.0` `leanchecker` Victory Auditor!
     - Use `NotificationTimeoutSeconds` (e.g., `600`) on `run_command` for long-running execution (NEVER poll in a shell sleep loop!).
     - If any shard hits transient network/rate-limit hiccup and exits fail-closed, inspect `state.json` cleanly and perform a safe idempotent resume (verified in R5/R6 `t26..t29`) strictly within the `$60.00` cap!

## Post-Run Verification & Deliverables
- Confirm final `state.json` (`0600`), exact verified row counts per shard (`13/13`), `finish_reason="length"` counts across all shards, Lean `4.36.0` `leanchecker` Victory Auditor verified theorem counts, exact USD spent & remaining Meta credit balance (`~$93.36 - spent`).
- Verify `SHA256SUMS` of all verified JSONL output files (`0` secrets, `0` host-path leaks in outputs, `PYCACHE=0`, `0` stray processes).
- Write comprehensive receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_WAVE2_R7_PHASE1_RECEIPT.md` (with full 64-char SHAs of all output shards, exact spend, Lean victory stats, and Phase-2 recommendation for remaining credits before Dec 9 15:00 PST!).
- Append concise entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_WAVE2_R7_PHASE1_RECEIPT.md --safety-scan --include-host-hygiene` -> `PASS`.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (canary + full Phase-1 rows/shards, Lean victory counts, exact USD spent & remaining, receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
