# Brief: Meta Wave-2 R7 Token-Cap & Canary Quality Gate Fix (`finish_reason="length"` Reasoning Starvation, `$0`)

## Root Cause Proven by Live Canary (`#6764`, `$0.005215` spent)
- Live 5-row canary on `track_b_ember_stem_p1` got **`5/5` HTTP `200`, `0` retries** — Meta `--mode chat` API works cleanly!
- However, **`4/5` (`80%`) hit `finish_reason="length"`** because the reasoning model consumed `1,008–2,046` `reasoning_tokens` inside `max_completion_tokens=2048` at `reasoning_effort="low"`, leaving only `1/5` valid JSON (`ERR_EMPTY_CONTENT: 1`, `ERR_JSON_PARSE: 3`).
- Remaining Meta credit is **`~$93.36`** expiring **`2026-12-09 15:00 PST`**. Canary cost was only `$0.005215` (`1,906` in / `10,049` out tokens).

## Objective (`$0`, ZERO `--live` calls!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_WAVE2_CHAT_PHASE1_RECEIPT.md` and inspect `run_meta_wave2.py` (`BatchSpec` table, pricing/budget estimator, canary validator, and `test_meta_wave2.py`) and implement a minimal, surgical R7 fix:

1. **Eliminate Reasoning-Token Starvation Across All 13 `BatchSpec` Shards:**
   - Raise `max_completion_tokens` across all 13 `BatchSpec` shards so reasoning tokens NEVER starve the structured JSON / Lean proof payload:
     - Standard JSON/STEM/synthesis shards (`reasoning_effort="low"`): `max_completion_tokens >= 4096` (gives `~2,000+` reasoning headroom PLUS `~2,000+` JSON output headroom!).
     - Formal Lean / deep proof shards (`reasoning_effort="medium"` or `"low"`): `max_completion_tokens >= 6144` (or `>= 4096` if `low`, ensuring at least `2.5x–3x` headroom above the `2,046` reasoning tokens observed in canary!).
   - Also check whether any prompt asks for excessively verbose prose before JSON — tighten system/user prompt instructions if needed (without changing dataset semantics!) to keep JSON concise and direct, AND verify `reasoning_effort` values match valid Meta API enums (`"low"`, `"medium"`, `"high"` — DO NOT guess unsupported values like `"minimal"` unless verified in Meta docs/schema!).
   - Re-verify the exact worst-case Phase-1 budget estimate in `--mode chat --dry-run` (`MAX_PHASE1_BUDGET_USD`): keep total worst-case Phase-1 strictly **`<= $60.00`** (comfortably under the `$93.36` expiring Dec-9 balance, leaving `>=$33` for Phase-2, and actual spend will be much lower than worst-case max_completion_tokens!). Document exact per-shard token caps, worst-case cap, and expected actual spend in the receipt.
2. **Add Fail-Closed Canary Quality Gate (`stop_reason` / `finish_reason="length"` — Direct Transfer of `ahrazzle/soko` `mcproof-holdout-cap`):**
   - In the canary execution path, explicitly compute and emit `valid_json_count`, `finish_reason_length_count`, `empty_content_count`, and `truncation_rate` (exact `Fraction` or integer ratio).
   - Fail closed (`ERR_CANARY_QUALITY_GATE`, non-zero exit code!) if `valid_json_count * 5 < total_rows * 4` (`<80%` valid JSON) OR `finish_reason_length_count * 5 > total_rows` (`>20%` length-truncated)!
   - Preserve all R5/R6 safety invariants (`P0-1`, `P1-1..3`, `P2-2..4`, read-only canary over verified shards, `state.json` `0600`, zero secret logging).
3. **Unit Tests (`t30`+):**
   - Add deterministic unit tests verifying:
     - `t30`: Canary with `4/5` `finish_reason="length"` fails closed (`ERR_CANARY_QUALITY_GATE`, non-zero exit) while `4/5` or `5/5` valid JSON (`<=1/5` truncated) passes!
     - Verify all 13 `BatchSpec` shards satisfy `max_completion_tokens >= 4096` (and `>= 6144` for `medium` effort) and worst-case Phase-1 budget `<= $60.00`.

## Mandatory Verification (`$0`, ZERO `--live` calls!)
- Run `3x -I -B` full `test_meta_wave2.py` (with live `leanchecker --fresh`) -> bit-exact deterministic (`0` stderr).
- Run `3x -I -B` `run_meta_wave2.py --mode chat --dry-run` -> bit-exact deterministic; verify row count (`5,604`), per-shard `max_completion_tokens`, and exact worst-case USD `<= $60.00`.
- Re-sync `SHA256SUMS` cleanly, verify `state.json` `0600` intact, `PYCACHE=0`.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on `run_meta_wave2.py`, `test_meta_wave2.py`, and your receipt.
- Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/META_WAVE2_R7_TOKEN_CAP_RECEIPT.md` (with full 64-char SHAs & before/after `BatchSpec` table).

## Done Criteria
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (new SHAs, new `max_completion_tokens` + worst-case budget, `t30` pass, receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
