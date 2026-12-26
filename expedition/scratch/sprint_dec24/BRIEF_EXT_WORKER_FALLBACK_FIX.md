# Brief: Systemic Kaizen Fix — Mid-Stream `model_refusal_fallback` Abort in `ext_worker_run.py` (gpt-6.1-terra)

TARGET FILE:
- `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (inspect around line 1064 and where Claude stream-json stdout is streamed/logged!).

PROBLEM (caught by `kaizen-delta-27` on `baez_pmp1_opus56.log:2`):
When invoked with `--cli claude --model claude-opus-5-6 --fail-on-fallback`, Anthropic CLI emits a JSONL event on line 2:
`{"type":"system","subtype":"model_refusal_fallback","trigger":"refusal","direction":"retry","scope":"session","original_model":"claude-opus-5-6","fallback_model":"claude-opus-5-5"}`
followed by `assistant.message.model == "claude-opus-5-5"`.
Currently `ext_worker_run.py` only inspects the log AFTER the subprocess exits, wasting the entire 600s timeout before returning `rc=4`!

REQUIRED FIX (minimal, surgical, fail-closed, zero regressions):
1. Read `ext_worker_run.py` carefully where Claude CLI runs and streams output to `--log`.
2. When `--cli claude` AND `--fail-on-fallback` is set:
   - Monitor the streamed JSONL log/stdout lines in real time (or lightweight 0.5s polling of the growing log file from the parent wait loop — zero deadlock risk on pipes!).
   - The instant a line parses as JSON with `subtype == "model_refusal_fallback"` OR (`type == "assistant"` with `message.model` mismatching the requested model family), immediately terminate the subprocess group cleanly (`SIGTERM`, then `SIGKILL` after 2s grace), flush the log, print the exact `[ext_worker_run]` fallback receipt noting `ABORTED_MID_STREAM`, and exit with `rc=4`!
   - When `--fail-on-fallback` is NOT set, preserve existing behavior unchanged (continue running and report `claude_models: SILENT_FALLBACK_DETECTED` at exit).
3. Add a fast deterministic unit test (offline mock script, zero network, zero real Claude calls!) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/test_ext_worker_fallback_abort.py` proving:
   - Case A (`--fail-on-fallback` ON, mock emits `model_refusal_fallback` then sleeps 60s): `ext_worker_run.py` aborts in `<5s` with `rc=4` and leaves zero orphan child processes!
   - Case B (`--fail-on-fallback` OFF, same mock): does NOT abort early, exits cleanly with `rc=0` and reports fallback!
   - Case C (`--fail-on-fallback` ON, matching model): exits `rc=0` cleanly!
4. Run the unit test in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) AND run `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"` (if available) + `python3 -I -B -m py_compile` on `ext_worker_run.py`!
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/KAIZEN_EXT_WORKER_FALLBACK_FIX.md` (`<=20L`) with exact diff stat, test timings, R4 receipts, and SHA-256 of patched `ext_worker_run.py`.
