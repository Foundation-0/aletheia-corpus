# Brief: `metaw2-chat-pivot` — Add Bounded-Concurrency `POST /v1/chat/completions` Mode to Meta Wave-2 Synth (`$0` Build + Tests)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO live paid spend in this worker!).

## Context (`#6677` Canary Catch)
- Live 1-shard canary (`scratch/LIVE_META_WAVE2_RECEIPT.md`, `398d2959`) proved `api.meta.ai/v1`:
  - `GET /v1/{status,models,batches,files}` = `200 OK`, `muse-{ember-1.0,spark-1.3,wonder-1.0}` live.
  - `POST /v1/batches` = `HTTP 404`: `{"error":{"code":null,"message":"batch API not enabled",...}}` (`$0.00` spent; `~$93.37` credit intact, expires `2026-12-09 15:00 PST`).
- Staged inputs (`scratch/meta_wave2_synth/staged/`, `13` shards / `5,604` rows, `SHA256SUMS` `b922e506`) are ALREADY priced at **`1.0x` (0% batch discount = `$26.969704 <= $28.00` exact `Fraction` cap)**!
- `POST /v1/chat/completions` on `api.meta.ai/v1` was already verified live in `EXP-META-SAM31-FIREWALL` (check any existing reference script in `$HOME/Projects/expedition/` read-only via `rg -n "api.meta.ai"` to confirm exact endpoint/auth/header/body/usage schema, ZERO secrets printed!).

## Objectives (`$0` — DO NOT RUN `--live`!)
1. **Preserve 100% of Audited Core (`run_meta_wave2.py` `715059e9` & `staged/` `b922e506`):**
   - Do NOT alter `staged/*.jsonl` or `staged/SHA256SUMS` (`b922e506`) — reset `staged/state.json` cleanly from the aborted `pending_submit` batch canary (and document the orphaned `file-1070742666047973` ID for optional cleanup).
   - Keep the R3-audited Track B `leanchecker --fresh` (`P443` Victory Auditor), Track A schema verifier, exact `Fraction` pricing ledger, and all existing `--mode batch` tests intact!
2. **Add Clean, Fail-Closed `--mode chat` Transport (`POST /v1/chat/completions`):**
   - Parse each staged batch-format JSONL line (`custom_id`, `body` containing `model`, `messages`, `max_tokens`/`temperature`, etc.) and dispatch via `POST https://api.meta.ai/v1/chat/completions` with bounded concurrency (`--concurrency`, default `8`, hard max `16`, stdlib `concurrent.futures.ThreadPoolExecutor` + `urllib.request` / keep zero external deps).
   - **Support Clean Canary Subset:** `--max-rows N` (e.g. `--max-rows 10` or `--only-shard <name>` for a tiny `$0.05` live canary before full `5,604`-row run!).
   - **Crash-Safe Resume & Zero Double-Spend:**
     - Maintain per-shard durable output JSONL (`results_chat/<shard>.jsonl`) + locked state ledger (`flock` + `os.fsync` per flushed batch/row) keyed by canonical `(shard_name, row_index, custom_id)` so restarts NEVER resend completed rows.
     - **Strict Exact-`Fraction` Pre-Dispatch + Live-Usage Cap:** Before dispatching every request, reserve its worst-case `Fraction` cost against `max_budget_usd`; on completion, reconcile actual `usage.{prompt_tokens, completion_tokens}` (falling back to worst-case reserve if `usage` is missing — fail-closed!) and immediately stop dispatching new rows if `actual_spent + reserved_inflight > max_budget_usd`!
     - **Fail-Closed HTTP Handling:** Bounded exponential backoff with jitter ONLY on `429` and `500/502/503/504` (max 4 retries, honoring `Retry-After`); **fail immediately** (no blind retries!) on `400/401/403/404` or persistent errors; sanitize all error strings so API keys can NEVER leak!
     - Emit output records in the EXACT format consumed by the already-audited Track A verifier and Track B `leanchecker --fresh` Victory Auditor (zero loss of audit guarantees!).
   - Also close the quick low-hanging `P2` items from `verification/reports/AUDIT_META_WAVE2_R3_DEC05.md` (`2398fbad`) if trivial and risk-free, without breaking any R3 invariant.
3. **Comprehensive `$0` Verification (`test_meta_wave2.py` + `audit-check`):**
   - Add local `http.server` mock tests for `--mode chat`:
     1. Happy-path multi-shard bounded concurrency -> exact Track A + Track B `leanchecker --fresh` victory pipeline.
     2. Crash/restart resume idempotency (already-completed rows sent `0` additional times!).
     3. Exact `Fraction` budget-cap halt (`actual + reserved > max_budget_usd` stops cleanly before overspend!).
     4. `429` + `Retry-After` retry recovery AND `404`/`401` immediate fail-closed halt (`0` retries!).
     5. Duplicate `custom_id` / malformed JSON / secret-redaction negative controls.
   - Run `test_meta_wave2.py` **`3x -I -B`** (bit-exact SHA-256 across all 3 runs, plus `-I -O -B` and `-I -B -W error`, `0` bare `assert`s).
   - Run `--mode chat --dry-run` **`3x -I -B`** confirming exact `$26.969704 <= $28.00` for `5,604` rows and `--only-shard track_b_ember_stem_p1 --max-rows 5 --dry-run` canary cap.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/meta_wave2_synth --safety-scan`.
4. **Final Turn (`SOP-17`):**
   - Write compact receipt `$HOME/Projects/expedition/scratch/META_WAVE2_CHAT_PIVOT_RECEIPT.md` with new SHA-256s, test counts, and exact diff summary ready for R4 delta audit.
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait` in the same final turn.
