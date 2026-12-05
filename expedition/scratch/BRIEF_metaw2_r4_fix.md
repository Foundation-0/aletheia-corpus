# Brief: `metaw2-r4-fix` — Close Meta Wave-2 R4 Blocking Defects (`1 P0 + 2 P1`) (`$0`, ZERO `--live` Calls)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO `--live` calls!).

## Audit Report to Close
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R4_DEC05.md` (`58dcbbec`) in `<=120L` slices.
- Close EVERY blocking defect in `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` & add loopback `http.server` reproducers in `test_meta_wave2.py` (do NOT touch `staged/*.jsonl` or `staged/SHA256SUMS` `b922e506`!):
  1. **`P0-1`:** Catch `http.client.HTTPException` (including `http.client.IncompleteRead` on truncated chunked 200 responses) cleanly inside the chat transport! Treat truncated/ambiguous 200 responses fail-closed: persist durable per-row `ambiguous_billed` tombstone + worst-case reserve accounting via `flock`+`fsync` in `results_chat/<shard>.ledger.json` & `state.json`, NEVER crash with an unhandled traceback, and NEVER resend that row on resume!
  2. **`P1-1`:** Persist durable per-row tombstone on `ChatAmbiguousBillingError` (keyed `shard|idx|cid`, `flock`+`fsync`) so subsequent resumes skip the tombstoned row (`0` double-POST!) and count its worst-case cost EXACTLY ONCE (never double-counting reserve + actual)!
  3. **`P1-2`:** When `--max-rows` limits a shard to fewer than its full staged row count, NEVER mark that shard `verified` in `state.json` and NEVER write/overwrite the full-shard `_verified.jsonl`! Mark it `partial_canary` and write canary verification summary to a disjoint canary path (e.g. `results_chat/<shard>_canary_<N>_verified.jsonl`) so a later full run cleanly finishes remaining rows and produces the true full-shard `_verified.jsonl`!
  4. Close any trivial/safe `P2` items from `AUDIT_META_WAVE2_R4_DEC05.md` that improve fail-closed robustness without altering audited Track A / Lean `4.36.0` verifier contracts.
- Add 3 new loopback `http.server` reproducer tests in `test_meta_wave2.py` covering `P0-1` (real truncated chunked 200 -> `IncompleteRead` caught, tombstoned, `0` double-POST on resume), `P1-1` (`ChatAmbiguousBillingError` tombstone + exact single worst-case cost across resume), and `P1-2` (`--max-rows` partial shard stays `partial_canary`, never touches full `_verified.jsonl`, full resume completes & verifies cleanly).
- Verify: `SHA256SUMS` `14/14 OK`, `test_meta_wave2.py` **`3x -I -B`** + `-I -O -B` + `-I -B -W error` bit-exact PASS, `--mode chat --dry-run` `3x -I` (`5,604` rows, `$26.969704 <= $28.00`), `audit-check --safety-scan --include-host-hygiene` **`PASS`**.
- Update `$HOME/Projects/expedition/scratch/META_WAVE2_CHAT_PIVOT_RECEIPT.md` with R4 Closure Table + new SHA-256s.
- **Final Turn (`SOP-17`):** Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
