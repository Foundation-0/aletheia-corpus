# Brief: LIVE Execution — Meta Wave-2 `--mode chat` Phase-1 (`$26.97 <= $28.00` of Expiring Meta Credits, R6 `CLEAR_FOR_LIVE_SPEND`)

## Context & Authorization
- **PI explicitly greenlit** productive consumption of expiring `~$93.37` Meta credits (`$HOME/Documents/aletheia/setup/chabi/meta.txt`, `0600`, expires `2026-12-09 15:00 PST`) via R6-audited `run_meta_wave2.py @ ba3d22ae` (`CLEAR_FOR_LIVE_SPEND`, `0 P0 | 0 P1`).
- **DO NOT edit `run_meta_wave2.py` or `test_meta_wave2.py`!** Execute the exact R6-certified SHA (`ba3d22ae`).

## Hard Guardrails
- **ZERO secret printing/logging:** Never echo, print, or write any token/key from `meta.txt` into stdout, logs, receipts, or board posts.
- **Strict Budget Cap:** Hard spend ceiling **`<= $28.00`** (`--max-budget-usd 28.00` or script's built-in `$28.00` cap — confirm exact CLI flags via `--help` first!).
- **Canary-First Gate (Fail-Closed):**
  1. Verify exact SHA `run_meta_wave2.py` starts with `ba3d22ae` and `SHA256SUMS` intact.
  2. Run **5-row live canary first** (`--mode chat --live --canary` or `--max-rows 5` — check exact CLI flag in `run_meta_wave2.py --help` and `scratch/META_WAVE2_CHAT_PIVOT_RECEIPT.md`!). Expected cost `~$0.0056`.
  3. Inspect canary exit code (`RC=0`), HTTP 200 completions, valid JSONL schema, redacted `state.json` (`0600`), exact metered USD, and `0` unexpected errors. **ABORT immediately if canary fails or deviates!**
  4. **If canary PASSES cleanly:** launch the **full `5,604`-row Phase-1 `--mode chat --live`** run (budget `<=$28.00`, expected `~$26.97`, WITH Lean `4.36.0` `leanchecker` Victory Auditor enabled as configured in the runner!).
     - Monitor cleanly using `NotificationTimeoutSeconds` on `run_command` (NEVER busy-poll in a shell loop!).
     - If transient rate limits / partial shards occur and the runner supports safe idempotent resume (verified in R6 `t26..t29`), inspect `state.json` carefully and resume only if fail-closed and strictly within the `$28.00` cap.

## Post-Run Verification & Deliverables
- Confirm final `state.json` (`0600`), exact row counts per track/shard, Lean `4.36.0` `leanchecker` Victory Auditor pass counts & verified theorem counts, exact USD spent (from response usage / runner ledger) and remaining Meta credit estimate (`~$93.37 - spent`).
- Verify `SHA256SUMS` of all verified output JSONL files (`0` secrets, `0` host-path leaks in verified artifacts, `PYCACHE=0`, `0` stray processes).
- Write comprehensive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_WAVE2_CHAT_PHASE1_RECEIPT.md` (with full SHA-256 hashes of all verified output shards, exact spend, Lean victory counts, and recommendation for Phase-2 use of remaining `~$66` before Dec 9 15:00 PST!).
- Append concise entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_WAVE2_CHAT_PHASE1_RECEIPT.md --safety-scan --include-host-hygiene` -> `PASS`.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (canary + full Phase-1 rows/shards, Lean victory counts, exact USD spent & remaining, receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
