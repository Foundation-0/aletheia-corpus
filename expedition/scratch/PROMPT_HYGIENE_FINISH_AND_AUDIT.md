You are an independent non-Claude systems engineer & auditor finishing and verifying the bounded-behavior Context Hygiene System (`aletheia-hygiene-v1`) in `$HOME/.gemini/config/plugins/aletheia-research/`.

BACKGROUND:
A prior worker built most of `aletheia-hygiene-v1` (writing `hooks/hygiene_policy.json`, hook scripts, `scripts/ext_worker_run.py`, `scripts/reanchor_receipt.py`, and tests) and exited with `RC=1` right during its final edits (see tail of `$HOME/Projects/expedition/scratch/HYGIENE_BUILD_claude.log`). Also, during its mid-flight edit, live Antigravity `PreToolUse` temporarily returned `tool call denied by pre-tool hook: ` (with an EMPTY reason string!) and blocked even redirected `qwen` worker launches and small `read_file` calls.

STRICT RULES:
- Work strictly as ONE agent. Do NOT spawn subagents.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. Zero bare `assert`s in production code. Zero `[REDACTED_SECRET:unix_home_path]` literals in committed plugin files (use `$HOME` / `os.path.expanduser("~")`). Keep `AGENTS.md` strictly `< 24,000 B`.
- Read `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/SKILL.md` (hooks section) so you verify the EXACT Antigravity hook response schema (how a `PreToolUse` deny passes a non-empty `reason` / `systemMessage` / stderr so Antigravity displays the actionable reason instead of blank `denied by pre-tool hook: `!).

TASKS:
1. Inspect ALL new/modified files in `$HOME/.gemini/config/plugins/aletheia-research/` (git status / mtime, `plugin.json` / `hooks/`, `scripts/`, `tests/`).
2. Audit and fix EVERY bug or incomplete piece:
   - **CRITICAL 1 (Deny Reason Visibility):** Verify the EXACT JSON output / exit-code protocol for `PreToolUse` in Antigravity so every denial surfaces a crisp, non-empty reason (e.g., `[HYGIENE-H3 BLOCKED] ...`). Never emit a blank deny!
   - **CRITICAL 2 (Allowlist & Anti-Lockout):** Verify `@coordinator` is NEVER locked out of:
     - `write_file` / `edit_file` to `scratch/PROMPT_*.md` and `scratch/BRIEF_*.md`
     - `run_command` launching external workers via `scripts/ext_worker_run.py` OR redirected `qwen`/`claude`/`vibe`/`muse`/`opencode`/`hermes`/`commandcode` (`> "$LOG" 2>&1`)
     - `scripts/reanchor_receipt.py`, `scripts/host_resource_guard.py`, `hyprctl`, `grim`, `pkill -x`, `aletheion-brightness-sync`, `aletheion-display`
     - `read_file` on images (`.png`, `.jpg`, `.webp`) and small `*_RECEIPT.md` (`<=2,500 B`) or bounded `<=20L` slices while under per-turn budget
     - Worker/subagent sessions MUST be cleanly exempted (not blocked by coordinator H1/H2/H3!).
   - **CRITICAL 3 (Per-Turn Budget H3 & Turn Reset):** Verify that `UserPromptSubmit` cleanly resets `turn_inspections=0` / `turn_bytes=0`, AND that normal allowlisted worker launches (`ext_worker_run.py` / redirected `qwen`...) do NOT consume the 2-inspection-call budget!
   - **CRITICAL 4 (H4 No-Claude-on-ML/RL):** Verify fail-closed block when launching `claude` on ML/RL/quantization/inference targets, while allowing `claude` on pure UI/systems/pure-Lean targets and allowing `qwen`/`vibe`/`muse` on ML/RL/quantization!
   - **CRITICAL 5 (Fail-Safe on Unexpected Crash):** If any hook script encounters an unexpected internal exception, log to `$HOME/.cache/aletheia-hygiene/hook_errors.log` and fail-open (exit 0) rather than bricking the coordinator with blank denials! Policy denials must be explicit, deterministic, and always carry a clear reason string.
3. Run full verification:
   - `python3 -I -B -m unittest discover -s $HOME/.gemini/config/plugins/aletheia-research/tests -v`
   - `python3 -I -O -B -m unittest discover -s $HOME/.gemini/config/plugins/aletheia-research/tests -v`
   - `python3 -I -B -W error -m unittest discover -s $HOME/.gemini/config/plugins/aletheia-research/tests -v`
   - `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` (MUST be 0 errors, 0 warnings!)
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <each new python file> --safety-scan` (0 issues, 0 `[REDACTED_SECRET:unix_home_path]` leaks!)
   - Live smoke test of `scripts/reanchor_receipt.py` (`<=15L / <=1,500 B`) and `scripts/ext_worker_run.py --help` / dry-run!
4. Write a concise `<=15`-line receipt to `$HOME/Projects/expedition/scratch/HYGIENE_SYSTEM_BUILD_RECEIPT.md` listing files, SHA-256 prefixes, exact hook events wired, `3x -I` test pass counts, `agy plugin validate --strict` verdict, and fixes applied during audit.

Print ONLY that <=15-line receipt on exit.
