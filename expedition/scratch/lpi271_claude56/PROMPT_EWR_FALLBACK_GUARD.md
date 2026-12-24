You are implementing a focused `SOP-26` systemic telemetry hardening upgrade for `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` inside a clean staging copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/ewr_fallback_patch`.

STRICT OPERATIONAL RULES:
- Work ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/ewr_fallback_patch` (do NOT edit the live plugin file directly; copy `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/ewr_fallback_patch/ext_worker_run.py`, edit the staged copy, generate a unified `.patch`, and run full 3-mode R4 tests!).
- Do NOT run `ls [REDACTED_SECRET:unix_home_path]/Projects/` or touch any ML directories.
- ZERO bare `assert` statements, ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`).

## What to Implement
When `--cli claude` runs with `--output-format stream-json`, Anthropic's server-side safety/fallback classifiers can silently serve an earlier model (`claude-opus-5-5`, `claude-opus-5`, `claude-opus-4-8`, `claude-sonnet-5-5`, `claude-sonnet-5`) while returning `rc=0` and no refusal text.

1. Add a pure, deterministic helper `audit_claude_stream_models(log_path: Path, requested_model: str) -> dict` inside `ext_worker_run.py` that:
   - Streams line-by-line over `log_path` (bounded/safe on malformed lines), collecting `message.model` counts and transition sequence `seq`.
   - Ignores auxiliary subagent Haiku calls (`claude-haiku-*`) when checking fallback unless the requested model itself is Haiku, while still recording them in `models_seen`.
   - Flags `silent_fallback = True` if ANY served primary model differs from `requested_model` (normalized lowercase; ignoring date suffixes only if exact prefix matches, e.g. `claude-opus-5-6` vs `claude-opus-5-6-2026...` is NOT a fallback, whereas `claude-opus-5-6` vs `claude-opus-5-5` or `claude-opus-5` IS a fallback!).
   - Records `first_fallback_line` (1-indexed) and `fallback_models` list.
2. Print a single clean receipt line in `ext_worker_run.py` output whenever `cli == "claude"` and `models_seen` is non-empty:
   - If clean: `claude_models: pure=<requested_model> counts=<...>`
   - If fallback detected: `claude_models: SILENT_FALLBACK_DETECTED requested=<...> served=<...> first_line=<N> counts=<...>`
3. Add an optional flag `--fail-on-fallback` (default `False` so existing callers don't break; when set and `silent_fallback` is True and `rc == 0`, return exit code `4`!).
4. Generate:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/ewr_fallback_patch/ext_worker_run_fallback.patch` (clean `diff -u` against live `ext_worker_run.py`),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/ewr_fallback_patch/test_fallback_audit.py` testing all edge cases (pure 5.6, pure 5.6 + haiku subagent, Turn-1 fallback to Opus 5, Turn-1 fallback to Opus 5.5, mid-turn sticky switchover `5.6 -> 5.5`, dated snapshot suffix non-false-positive, malformed JSON lines, `--fail-on-fallback` rc=4), passing byte-identically across all 3 R4 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/ewr_fallback_patch/RECEIPT_FALLBACK_PATCH.md` (`<=20L`, SHA-256 hashes, test counts, zero em/en dashes).
