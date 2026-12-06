# Brief: Meta Wave-2 R8 Unicode `isalpha()` Infinite-Loop Fix + `$0` Local Phase-2 `leanchecker --fresh` Harvest over Saved `2,412` Track B Rows

## Root Cause (`#6823`)
- All **`5,604/5,604`** live Meta Wave-2 Phase-1 HTTP rows are ALREADY saved on disk (`staged/results_chat/`, Track A `3,191/3,192` already `verified`, `$30.517319` cum spend).
- Phase-2 verification stalled in an infinite `while i < n` loop at `run_meta_wave2.py:3230-3234,3355` (`_extract_lean_theorems_and_check_scopes`) when encountering Unicode identifiers like `α` (`def ... : α :=`): `ch.isalpha()` matched Unicode `α` at `depth == 0`, while `_LEAN_IDENT_CHAR_RE` matched ASCII-only `[A-Za-z0-9_']` -> `j == i`, `word == ""`, `i = j` forever (`9` saved Track B rows affected; also check `:3176,3182,3260,3276` and EVERY `.isalpha()`/`.isalnum()` loop in `run_meta_wave2.py`!).

## Objective (**STRICTLY `$0.00` — ZERO LIVE HTTP / API CALLS!**)
1. **Fix ALL Unicode `isalpha()` / Scanner Progress Bugs in `run_meta_wave2.py`:**
   - Audit EVERY `while i < n` loop and EVERY `.isalpha()` / `.isalnum()` call in `run_meta_wave2.py` (especially `_extract_lean_theorems_and_check_scopes` `:3176,3182,3230-3234,3260,3276,3355`).
   - Use proper Lean identifier scanning (handling Unicode letters `α, β, ℝ, ℕ, ...` AND French quotes `«...»` cleanly, while restricting Lean keywords to ASCII word tokens) AND add a fail-safe monotonic progress invariant (`assert`/guard `j > i` -> `i = j if j > i else i + 1`, with **ZERO bare `assert`s**!) so NO input string can EVER infinite-loop the scanner!
2. **Add Regression Unit Test `t31` in `test_meta_wave2.py`:**
   - Test Unicode Greek/math types & identifiers (`def f : α -> β := ...`, `theorem foo (x : ℝ) : x = x := rfl`, `«α»`, combining marks, `∀`/`∃`, exact `track_b_wonder_lean_hard:0007` pattern) — proving deterministic termination, accurate theorem/scope extraction, and zero false bans!
   - Run `3x -I -B` `31/31` `test_meta_wave2.py` (with live `leanchecker --fresh`) + `-O` + `-W error` -> bit-exact deterministic (`0` stderr)!
3. **Run `$0.00` Local-Only Phase-2 Verification + Live Lean `4.36.0` `leanchecker --fresh` Victory Auditor over Saved `2,412` Track B Rows:**
   - **HARD RULE: ZERO HTTP / API / `--live` NETWORK CALLS!** Verify the exact offline/resume-verify path in `run_meta_wave2.py` (confirming `0` Meta API requests are issued — e.g., unset or pass no live API key / verify `--mode chat` resumes strictly from existing `staged/results_chat/` with `0` HTTP calls, AND confirm `state.json` `spend_usd` stays bit-exact `$30.517319`!).
   - Run Phase-2 static validation + live Lean `4.36.0` `lake`/`leanchecker --fresh` Victory Auditor across ALL `6` saved Track B shards (`ember_stem_p1`, `ember_stem_p2`, `ember_lean_p1`, `ember_lean_p2`, `wonder_lean_hard`, `spark_lean_corpus`)!
   - Use `NotificationTimeoutSeconds=900` on `run_command` (NEVER shell sleep loops!).
4. **Verify Hygiene, Resync `SHA256SUMS`, & Write Receipt:**
   - Confirm `state.json` (`0600`) spend unchanged (`$30.517319`, `$0.00` new spend!), exact per-shard verified row counts across ALL `13/13` shards (`7` Track A + `6` Track B), exact **`leanchecker --fresh`-verified Lean `4.36.0` proof counts** per shard (`ember_lean_p1`, `ember_lean_p2`, `wonder_lean_hard`, `spark_lean_corpus`)!
   - Resync `SHA256SUMS` cleanly, verify `PYCACHE=0`, `0` secrets, `0` stray procs.
   - Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan --include-host-hygiene` on `run_meta_wave2.py`, `test_meta_wave2.py`, `verified_outputs/`, and your receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_WAVE2_R8_PHASE2_VICTORY_RECEIPT.md`.
   - Append concise row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (new `run_meta_wave2.py` SHA, `31/31` test PASS, exact `13/13` shard verified counts, exact **`leanchecker --fresh`-verified Lean `4.36.0` proof totals**, `$0.00` new spend / `$30.517319` cum, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
