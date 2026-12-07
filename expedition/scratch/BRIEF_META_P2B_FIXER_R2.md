# Surgical R2 Fix: Meta Wave-2 Phase-2b (`P0-1R` + `P1-3R` + `P2-1R..6R`, `$0.00` Live Spend)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R2_DEC06.md` (`sha256:233276ce1d2e987151dc73d4b24aefc6cbbdffaa3854e514ff1a141e8cb7eba7`) and `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R2_CRITIQUES.md` (`sha256:8d43495abb1ea9a3f86e3355dbe5c624d822d9c11287f09a3e001e36f84c6ad7`).
- **STRICT ZERO LIVE SPEND (`$0.00`):** DO NOT call live APIs, DO NOT read/print `chabi/*` or `credentials.toml`, DO NOT upload to HF, DO NOT modify Option A1 (`run_meta_wave2.py` `89125640`, `test_meta_wave2.py` `c2742cc1`, `staged/` 14/14, `staged_phase2/` 17/17, `staged_phase2b/SHA256SUMS` `22b08521`).
- **HOLD_PRIVATE_TOS (`0600`):** Keep `NON600=0` (`0700` dirs, `0600` files, including mid-wave writes!).

## Exact Fixes Required
1. **Close `P0-1R` (REPRO1 — retry lockout after `halted_ambiguous`/`halted_incomplete`/`halted_budget`):**
   - Fix `validate_phase2b_canary_receipt` (around `:1112`) so valid prior-wave statuses that ALREADY passed the genuine Wave-1 canary gate (`in_progress`, `complete`, `partial_canary`, `halted_ambiguous`, `halted_incomplete`, `halted_budget` — ONLY when the persisted `phase2b_canary_gate` / `canary_quality_gate` proof is genuinely `PASS`!) do NOT lock out wave resumption, while STILL failing closed on blank/unknown status, `verification_failed`, or failed/missing canary proof!
   - Add explicit regression test reproducing `REPRO1` (`halted_ambiguous`, `halted_incomplete`, `halted_budget` resume succeeds when canary passed, fails closed when canary failed or status is blank/invalid!).
2. **Close `P1-3R` (REPRO2 — `--phase2b-canary` skipping `_require_no_verification_failed_shards`):**
   - Enforce `_require_no_verification_failed_shards` on `--phase2b-canary` as well (around `:2213, :2752`) so a prior `verification_failed` shard can NEVER be laundered into `partial_canary`!
   - Add explicit negative-control regression test reproducing `REPRO2`.
3. **Close ALL `P2-1R..P2-6R` cleanly:**
   - Blank status fail-closed; live manifest SHA check; dry-run lock; offline `--max-rows > $1` guard; `--only-shard` `catalog_complete`/`track_b_cap`/`finally OSError` handling; atomic `0600` creation (zero mid-wave `0644` window via `os.open(..., 0o600)`).

## Required Verification Gates ($0.00 Live Spend)
- Run full test suite incl. live `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, `0 B` err) + new `REPRO1`/`REPRO2` & P2 regression tests.
- `3x` `python3 -I -B` bit-exactness parity on BOTH test suite AND dry-run.
- Verify `0` overlap vs `14,404` prior rows, A1 artifacts untouched (`89125640`, `22b08521`), `NON600=0`, `PYCACHE=0`, and `$HOME/.local/bin/aletheia audit-check` `PASS` on runner, tests, staged_phase2b, receipt, and `AUDIT_LOG.md` tail.
- Write concise receipt to `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_FIX_R2_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, receipt path + SHA-256 + parity/test counts) AND `swarm_wait` in the same response.
