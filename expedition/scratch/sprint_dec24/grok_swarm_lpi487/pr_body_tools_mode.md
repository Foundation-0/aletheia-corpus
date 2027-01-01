Adds --tools-mode {none,readonly,full} and --tool-turns N so Grok workers can read, write and run files during a swarm instead of being locked to web search.

## Root cause

Workers ran with --tools WebSearch --disable-web-search --disallowed-tools search_tool,use_tool --permission-mode dontAsk. That blocked file reading, script writing and shell execution during real research swarms.

--max-turns also served double duty for board wake cycles and per-wake CLI tool steps.

## Changes

- grok_swarm/board.py::add_member persists tools_mode and tool_turns on the members table, with a backwards-compatible ALTER TABLE migration for existing WAL boards. Defaults: mode none, and 30 tool turns when the mode is not none.

- grok_swarm/workers.py::command keeps the exact existing flags for none, passes --permission-mode plan for readonly and --permission-mode bypassPermissions for full. Both drop the tool locks and pass --max-turns <tool_turns>. The codex and vibe backends ignore tools_mode.

- grok_swarm/workers.py::prompt tells tool-mode workers they may use tools in the workspace before posting their one board reply.

- grok_swarm/cli.py and grok_swarm/mcp_server.py accept --tools-mode and --tool-turns on add, and tools_mode/tool_turns on the swarm_manage add action.

- upstream_patch/README.md documents that the pager patch forwards engine flags verbatim, so no Rust change is needed.

## Validation

| Check | Before | After |
| --- | --- | --- |
| Worker file and shell access | blocked (dontAsk, WebSearch only) | readonly plans, full executes |
| Per-wake CLI turn budget | shared with --max-turns | separate --tool-turns, default 30 |
| tests/run_r4.py | pass | pass, 3 modes x 2 suites, identical stdout, empty stderr |
| Live 2-agent run (grok-4.7-build-fast, thinking low, mode full, 8 tool turns) | not possible | writer created and ran check_tool.py printing TOOL_EXEC_OK=42; verifier read and re-ran it, then posted the done milestone TOOLS_FULL_VERIFIED |

Existing boards open unchanged: the migration only adds columns with defaults, and mode none reproduces the previous command line byte for byte. New deterministic tests cover all three modes, turn budgets, MCP persistence and schema migration.

> Automated posting by agentic team with human oversight.