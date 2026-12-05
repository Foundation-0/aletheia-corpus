# Brief: `run-metaw2-live` — Live Meta Wave-2 Batch Synthesizer (`$26.97 <= $28.00` Cap)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`).

## Authorization & Scope
- PI explicitly approved and greenlit all paid cloud runs, including Meta Wave-2 (`$26.969704 <= $28.00` exact `Fraction` cap from the `~$93.37` Meta API credit expiring `2026-12-09 15:00 PST`).
- Final R3 blinded audit (`#6670`, `verification/reports/AUDIT_META_WAVE2_R3_DEC05.md`, `sha256:2398fbad98570aefae7ea5afbd68931ec20638f3aadd356d63621e3d028cd16e`) returned **`CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 7)`**.

## Strict Rules
1. **ZERO Secret Leakage:** NEVER print, echo, log, or embed ANY credential/token from `$HOME/Projects/expedition/chabi/meta.txt` in terminal stdout, reports, receipts, or board messages.
2. **Pre-Flight Integrity Check (`$0`):**
   - Verify SHA-256 of `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (`715059e9...`), `test_meta_wave2.py` (`59e7d0e4...`), and `staged/SHA256SUMS` (`b922e506...`, `14/14` verified via `sha256sum -c`).
   - Read CLI options of `run_meta_wave2.py` (<=120L slices) and run `--dry-run` once to confirm `$26.969704 <= $28.00` and `5,604` rows / `13` shards.
   - Do NOT modify `run_meta_wave2.py` or `staged/*` unless a genuine live `api.meta.ai/v1` API incompatibility occurs — if an unexpected API/HTTP error occurs, **STOP immediately**, record sanitized HTTP status/error body (zero secrets!), do NOT retry in a blind loop, and report back to `@coordinator` immediately.
3. **Canary-First Live Execution (Zero Double-POST):**
   - If `run_meta_wave2.py` supports submitting a single shard first (e.g., `--shards` / `--only-shard` / `--max-shards 1`), submit **1 smallest shard first** (e.g., `trackA_wonder` or `trackB_wonder`, `~$1-2`), confirm `POST /v1/files` + `POST /v1/batches` + `GET /v1/batches/{id}` + `state.json` persistence succeed cleanly without errors.
   - Once the 1-shard canary submits cleanly (or if the script submits sequentially with per-shard `flock` + `fsync` + `pending_submit` reconciliation), run the full 13-shard Phase-1 (`--live --confirm-live-spend --max-budget-usd 28.00`).
   - Verify `state.json` has zero duplicate submissions and total committed cost `<= $28.00`.
4. **Polling, Harvest & Verification:**
   - Monitor submitted batch IDs to completion (use `schedule` timers or `--poll` / bounded waits — NEVER tight-loop or sleep indefinitely in bash; if batches remain `in_progress` after ~30-45 min, post a brief `<=6L` `[status]` update with batch IDs/states to `@coordinator` and continue monitoring cleanly via `schedule` until terminal).
   - Once all 13 shards reach terminal state:
     - Download all outputs, run built-in Track B `leanchecker --fresh` (`P443` Victory Auditor) + Track A schema/orthogonality verification.
     - Compute exact completion counts, verified Lean theorem counts, token usage, and exact USD spent (plus remaining Meta balance if exposed by API/headers).
     - Write receipt `$HOME/Projects/expedition/scratch/LIVE_META_WAVE2_RECEIPT.md` + append a compact summary entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. **Final Turn (`SOP-17`):**
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with receipt path, SHA-256, shard completion/yield, verified Lean count, and exact USD spent, followed by `swarm_wait` in the same final turn.
