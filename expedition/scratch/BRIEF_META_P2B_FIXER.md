# Meta Wave-2 Phase-2b Pre-Spend Blocker Fix (P0-1 + 5 P1s, $0.00 Live Spend)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first and follow all verification gates (`3x -I` bit-exactness, `audit-check`, `PYCACHE=0`, `NON600=0`, `0` bare `assert`s, `0` `/home/<user>` literals).
- **STRICT ZERO LIVE SPEND (`$0.00`):** DO NOT call live external paid APIs, DO NOT read or print `$HOME/Projects/expedition/chabi/*` or `credentials.toml`, DO NOT upload to Hugging Face, DO NOT commit raw API outputs to git, and DO NOT modify completed Option A1 verified outputs (`89125640`).
- **HOLD_PRIVATE_TOS (`0600`):** Preserve strict `0600` file perms (`0700` dirs) on every Meta Wave-2 private output/staging artifact (`NON600=0`).

## Input Artifacts (Read Full Details)
1. Pre-spend audit report: `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_DEC06.md` (`sha256:898eb1f203e7b5f2796d6a92a3ba4607a0fc4b97003566fef72eae80e3bea9dd`)
2. Critiques & repro details: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_CRITIQUES.md` (`sha256:0da7001ee415caa3000c456b419c26052f5d26c21437859ec9142aa50a7891e6`)
3. Prior Phase-2b design receipt: `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_DESIGN_RECEIPT.md` (`fd21056f`)

## Exact Required Fixes (ALL P0 + ALL 5 P1s + Clean P2s)
1. **P0-1 (`validate_phase2b_canary_receipt` Wave-2+ lockout):**
   - Fix the wave handoff so Wave 2..K never fail with `ERR_PHASE2B_CANARY_REQUIRED` after Wave 1 finishes shard 1 (preserve/carry `canary_quality_gate` or read the canonical canary receipt across multi-wave continuations cleanly without loosening the genuine Wave-1 canary fail-closed gate!).
   - Add an explicit multi-wave offline mock regression test (`Wave 1 -> Wave 2 -> ... -> Wave 5`, all 24 shards / 17,280 rows) proving zero `ERR_PHASE2B_CANARY_REQUIRED` lockouts AND a negative-control test proving an actually failed/missing canary STILL blocks Wave 1 & Wave 2+ fail-closed!
2. **P1-1 (`--max-rows > 31` coupled to `$0.10` cap):**
   - Decouple/guard the row-limit and cap-budget semantics cleanly per the audit report so canary/smoke caps and full-wave runs have explicit, coherent, fail-closed CLI guards with unit-test coverage.
3. **P1-2 (5 waves `14,6,2,1,1` vs "once" receipt + dropped `_wsum`):**
   - Reconcile wave scheduling, receipt schema, and `_wsum` accounting across all scheduled waves (no dropped wave summaries, exact sum reconciliation matching the `$33.50` hard cap and `$35.009188` ceiling, honest docs/receipt wording).
4. **P1-3 (A1 dedup stale `verified_jsonl_sha256` & masked `verification_failed` exit 0):**
   - Fix dedup/provenance digest consistency (without mutating A1 verified outputs `89125640`) and ensure any `verification_failed` condition exits non-zero (fail-closed, never masked as exit 0).
5. **P1-4 (Missing `try/finally` `0600` guard):**
   - Wrap sensitive file writes/staging paths in atomic `0600` (`os.open(..., 0o600)` + `try/finally` `os.chmod(..., 0o600)`) and directory `0700` guards so interrupted runs never leave world/group-readable artifacts.
6. **P1-5 (Dry-run drift check):**
   - Close the dry-run drift check gap flagged in `AUDIT_META_WAVE2_P2B_DEC06.md` and cover it with a regression test.
7. **P2 cleanup:** Address low-risk P2s from the report where surgical and clean; document any intentionally deferred P2s clearly.

## Required Verification Gates ($0.00 Live Spend)
- Run full unit + regression test suite including live `$HOME/.local/bin/leanchecker --fresh` (`RC=0`), multi-wave mock handoff (`W1..W5`), negative-control canary failure, and `verification_failed` non-zero exit check.
- Run `3x` `python3 -I -B` bit-exactness parity on dry-run AND test suite.
- Verify `NON600=0` across all private Meta Wave-2 files (`0600`) and dirs (`0700`), `PYCACHE=0`, `0` overlap vs all `14,404` prior rows (`5,604` P1 + `8,800` A1), A1 digest `89125640` untouched, regenerated `SHA256SUMS` passing `sha256sum -c`, and `$HOME/.local/bin/aletheia audit-check` `PASS`.
- Write concise receipt to `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_FIX_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, receipt path + SHA-256 + test/parity counts) AND call `swarm_wait` in the same response (zero `tool_calls=[]`).
