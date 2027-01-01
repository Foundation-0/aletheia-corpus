# Upgrade `grok-swarm`: Autonomous Tool Execution (`--tools-mode {none,readonly,full}` + `--tool-turns`)

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any external README/PR prose.

## Diagnosis (from our first live research run)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/grok_swarm_repo/grok_swarm/workers.py`, `grok` workers are currently locked to `--tools WebSearch --disable-web-search --disallowed-tools search_tool,use_tool --permission-mode dontAsk`, which blocks file reading, script writing, and bash/Python execution during real research swarms. Also `--max-turns` is overloaded for both board wake cycles and per-wake CLI tool steps.

## Exact Changes to Implement in `grok_swarm_repo/`
1. Add `--tools-mode {none,readonly,full}` (default `none` so all existing zero-tool tests remain backwards-compatible, while real research swarms pass `--tools-mode full` or `readonly`) and `--tool-turns N` (default `30` when `tools-mode != none`, else `max_turns`) to:
   - `grok_swarm/board.py` (persist `tools_mode` and `tool_turns` cleanly in the worker/seat SQLite schema or metadata with backwards-compatible schema migration for existing WAL boards!),
   - `grok_swarm/cli.py` (`add` subcommand) and `grok_swarm/mcp_server.py` (`add` tool schema),
   - `grok_swarm/workers.py` (`grok` backend command builder):
     - `none`: keep exact existing flags (`--tools WebSearch --disable-web-search --disallowed-tools search_tool,use_tool --permission-mode dontAsk`),
     - `readonly`: drop `--tools`/`--disable-web-search`/`--disallowed-tools`, pass `--permission-mode plan --no-subagents --no-memory --max-turns <tool_turns>`,
     - `full`: drop `--tools`/`--disable-web-search`/`--disallowed-tools`, pass `--permission-mode bypassPermissions --no-subagents --no-memory --max-turns <tool_turns>`.
     - Also ensure `codex` and `vibe` backends respect `tools_mode` cleanly (or ignore safely with clear docs).
   - Keep `upstream_patch/grok-swarm.patch` cleanly synced if needed (or document `--tools-mode` passthrough).
2. Add comprehensive deterministic tests in `tests/verify_grok_swarm.py` covering `tools_mode` in `{none, readonly, full}`, `--tool-turns`, and schema persistence.
3. Run `python3 -I -B tests/run_r4.py` inside `grok_swarm_repo/` and confirm 100% PASS (3 modes, identical stdout per suite, empty stderr).
4. Run ONE fast live 2-agent tool-execution smoke test (`grok-4.7-build-fast --thinking low --tools-mode full --tool-turns 8`) in a temp dir `/tmp/grok_swarm_tools_smoke`:
   - `@writer`: create `check_tool.py` that prints `TOOL_EXEC_OK=42`, run `python3 check_tool.py`, then post `@verifier verified TOOL_EXEC_OK=42 in check_tool.py`.
   - `@verifier`: read and run `check_tool.py`, confirm output `TOOL_EXEC_OK=42`, and post `[done] @coordinator TOOLS_FULL_VERIFIED`.
   - Save transcript/receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/TOOLS_MODE_LIVE_SMOKE_RECEIPT.json`.
5. Update `grok_swarm_repo/README.md` concisely to document `--tools-mode` and `--tool-turns`, gate with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict README.md` (`0/0 PASS`).
6. Open a clean PR on `ahrazzle/grok-swarm` (`feat/worker-tools-mode`) from a fresh clone `/tmp/pr_grok_swarm_tools`, gate the PR body with `verify_apros_gate.py --dupes --strict` (`0/0 PASS` staged AND live read-back!), and write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/TOOLS_MODE_PR_RECEIPT.md`.
   - Zero `/home/<user>` paths, zero secrets, zero internal IDs (`LPI-*`/`SOP-*`) anywhere in repo or PR body.
