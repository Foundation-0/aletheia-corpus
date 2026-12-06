# Blinded 2-Arch H4 Pre-Spend Final Clearance (R3): Meta Wave-2 Phase-2b (`100% muse-ember-1.0`, `$33.50` Cap)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT ZERO LIVE SPEND (`$0.00`):** DO NOT call live paid APIs, DO NOT read/print `chabi/*` or `credentials.toml`, DO NOT copy keys or raw API outputs into snapshots, DO NOT upload to Hugging Face.
- **STRICT H4 (0 CLAUDE):** ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage ONLY code, tests, manifest, and receipts (ZERO secrets, ZERO raw API outputs) in `$HOME/.cache/aletheia-snaps/meta_p2b_r3_audit/` with `0700`/`0600` perms, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Targets to Verify (R2 `HOLD 1|1|6` -> Fix R2 Receipt)
- Prior R2 Report: `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R2_DEC06.md` (`233276ce`).
- Fix R2 Receipt: `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_FIX_R2_RECEIPT.md` (`sha256:f941d16d62849d2391c1a2be67f69323b4e699845b88b5467fe80d23f26b3052`).
- Adversarially verify closures (`run_meta_wave2_p2b.py 6578314b`, `test_meta_wave2_p2b.py 7ef374f6`):
  - `P0-1R`: `halted_ambiguous`/`halted_incomplete`/`halted_budget` resume allowed ONLY with verified canary gate + ledger prefix + disk SHA, still failing closed on blank/invalid/failed canary (`REPRO1=3`, `14` neg controls).
  - `P1-3R`: unconditional `_require_no_verification_failed_shards` enforced across `--phase2b-canary` (pre-key-read / pre-dispatch / offline; `REPRO2=true`).
  - `P2-1R..6R`: blank status fail-closed, live manifest+gen SHA, dry-run outer lock, offline `--max-rows > $1` guard, 24-shard `catalog_complete`/caps/`finally OSError`, atomic `0600` W2 write hook (0 mid-wave `0644`).

## Host Independent Parity Checks ($0.00 Live Spend)
- Confirm A1 immutability (`run_meta_wave2.py` `89125640`, `test_meta_wave2.py` `c2742cc1`, `staged/` 14/14, `staged_phase2/` 17/17, `staged_phase2b/SHA256SUMS` 25/25 `22b08521`), `0` overlap vs `14,404` prior rows, `NON600=0` (`4d 0700`/`29f 0600`).
- Run `3x` `python3 -I -B` bit-exactness on test suite (at least 1 full run with live `$HOME/.local/bin/leanchecker --fresh RC=0` + `3x -I` `--skip-leanchecker` parity) AND `3x -I` dry-run parity.
- Confirm `PYCACHE=0` and `$HOME/.local/bin/aletheia audit-check` `PASS` on runner, tests, `staged_phase2b/`, report, critiques, and `AUDIT_LOG.md` tail.

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R3_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R3_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry (`CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD`) to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, explicit `CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
