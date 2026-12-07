# Brief: `metaw2-r5-fix` — Close Meta Wave-2 R5 Defects (`1 P0 + 3 P1`) in `scratch/meta_wave2_synth/` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO `--live` calls!).

## Audit Report to Close
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R5_DEC05.md` (`sha256:63f8b371959455364fdcb1df793e3114ca531e1962ab5429331eaa7c947bc7c5`) in `<=120L` slices.
- Close EVERY blocking defect cleanly in `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (do NOT touch `staged/*.jsonl` or `staged/SHA256SUMS` `b922e506`!):
  1. **`P0-1` (Multi-Shard Same-Track Resume Self-Rejection in Chat & Batch):** Fix `:7629-7638,7714-7766` & `:5736-5803` so preloading `seen_*_by_track` excludes the CURRENT shard being re-verified (or tracks `(record_id -> owning_shard_name)` so re-verifying a shard NEVER collides with its OWN prior `_verified.jsonl`, ONLY flagging genuine cross-shard collisions with a DIFFERENT shard, and NEVER unlinking valid sibling `verified_outputs/*`!).
  2. **`P1-1` (Iterative `_redact_json_values` / RecursionError Guard):** Make `_redact_json_values` iterative (explicit stack, zero recursion limit crash even at `depth=2000`!) AND guard any post-200 processing exception with fail-closed `ambiguous_billed` tombstone!
  3. **`P1-2` (Canary-Over-Verified Shard Protection):** If a shard is ALREADY `verified` in `state.json`, `--max-rows` canary MUST NOT downgrade its `state.json` status to `partial_canary` or skip dedup (either refuse canary against an already-verified shard cleanly OR run read-only without mutating verified shard state!).
  4. **`P1-3` (Preserve `victory_audit` on Non-Lean Re-Run):** In `:7714-7774`, preserve existing Track B `victory_audit` metadata when re-running a non-Lean shard or updating unrelated shard metadata!
  5. Close any trivial/safe `P2` items from `AUDIT_META_WAVE2_R5_DEC05.md` without altering Track A / Lean `4.36.0` verifier contracts.
- Add 4 new unit tests (`t26..t29`) in `test_meta_wave2.py` explicitly reproducing `P0-1` (2+ same-track shards re-run cleanly without self-rejection or unlinking), `P1-1` (`depth=1500` nested JSON redaction without `RecursionError`), `P1-2` (canary over already-verified shard preserves `verified` status), and `P1-3` (non-Lean re-run preserves `victory_audit`).
- Run `test_meta_wave2.py` **`3x -I -B`** + `-I -O -B` + `-I -B -W error` (`29/29` bit-exact, live `leanchecker --fresh`), `--mode chat --dry-run` `3x -I` (`5,604` rows, `$26.969704 <= $28.00`), `SHA256SUMS 14/14 OK`, and `audit-check --safety-scan --include-host-hygiene` **`PASS`**.
- Update `$HOME/Projects/expedition/scratch/META_WAVE2_CHAT_PIVOT_RECEIPT.md` with R5 Closure Table + new SHA-256s.
- **Final Turn (`SOP-17`):** Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
