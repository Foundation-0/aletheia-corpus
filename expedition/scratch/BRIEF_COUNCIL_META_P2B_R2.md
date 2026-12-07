# Blinded 2-Arch H4 Pre-Spend Re-Audit (R2): Meta Wave-2 Phase-2b (`100% muse-ember-1.0`, `$33.50` Cap)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT ZERO LIVE SPEND (`$0.00`):** DO NOT invoke live Meta/external paid APIs, DO NOT read/print `$HOME/Projects/expedition/chabi/*` or `credentials.toml`, DO NOT copy raw API keys or private Meta API raw outputs into snapshots, DO NOT upload to Hugging Face.
- **STRICT H4 (0 CLAUDE):** ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage ONLY code, tests, manifest, and receipts (ZERO secrets, ZERO raw API outputs) in `$HOME/.cache/aletheia-snaps/meta_p2b_r2_audit/` with `0700`/`0600` perms, run blinded audits, and delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Targets to Verify (R1 Report -> Fix Receipt)
1. Prior R1 Report: `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_DEC06.md` (`898eb1f203e7b5f2`, `HOLD 1|5|6`).
2. Fix Receipt: `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_FIX_RECEIPT.md` (`sha256:051afb887024d81f3a7e7950b26c2a8ce45851ca669146ee0a22a2a5567883ce`).
3. Verify ALL closures adversarially (code inspection + live offline host repro):
   - **`P0-1`:** Multi-wave handoff (`W1..W5`, `[14,6,2,1,1]`) carries `phase2b_canary_gate`/`canary_quality_gate` cleanly without `ERR_PHASE2B_CANARY_REQUIRED` lockout while STILL failing closed on all 6 negative-control canary failures!
   - **`P1-1`:** `--max-rows` decoupled cleanly + Wave-2+ cap guard prevents budget overruns (`$33.50 <= $35.009188`, `$1.509188` buffer).
   - **`P1-2`:** 5-wave `[14,6,2,1,1]` schedule, `wave_summary`/`catalog_complete` accounting, and honest runbook/receipt reconciliation.
   - **`P1-3`:** A1 dedup `verified_jsonl_sha256`/count sync + non-zero `ERR_PRIOR_SHARD_VERIFICATION_FAILED` (never masked exit 0).
   - **`P1-4`:** `try/finally` `_fchmod_nofollow` `0600` guard across all sensitive writes.
   - **`P1-5`:** `ERR_PHASE2B_STAGED_DRIFT` dry-run drift detection.
   - **`P2-1..P2-6`:** Verify all 6 P2 closures & check for any newly introduced regressions or edge cases!

## Host Independent Parity Checks ($0.00 Live Spend)
- Confirm immutability of completed Option A1 artifacts (`run_meta_wave2.py` `89125640`, `test_meta_wave2.py` `c2742cc1`, `staged/` 14/14, `staged_phase2/` 17/17, `staged_phase2b/SHA256SUMS` 25/25 `22b08521`).
- Confirm `0` overlap vs all `14,404` prior rows (`5,604` P1 + `8,800` A1) and `NON600=0` (`0700` dirs, `0600` files).
- Run `3x` `python3 -I -B` bit-exactness on test suite (w/ live `$HOME/.local/bin/leanchecker --fresh RC=0`) AND dry-run.
- Confirm `PYCACHE=0` and `$HOME/.local/bin/aletheia audit-check` `PASS` on runner, tests, staged_phase2b, report, critiques, and `AUDIT_LOG.md` tail.

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R2_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R2_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry (`CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD`) to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, explicit `CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
