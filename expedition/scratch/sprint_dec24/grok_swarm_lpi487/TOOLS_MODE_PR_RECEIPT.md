# Tools-mode PR receipt

- PR: https://github.com/ahrazzle/grok-swarm/pull/2 (OPEN, base main, head feat/worker-tools-mode)
- Commit: b817571 "Add --tools-mode and --tool-turns for Grok workers" (7 files, +189/-26)
- Clone used: /tmp/pr_grok_swarm_tools (fresh `gh repo clone ahrazzle/grok-swarm`)

## Gates

- PR body staged: `verify_apros_gate.py --dupes --strict pr_body_tools_mode.md` -> PASS, 0 failures, 0 warnings
- PR body live read-back (`gh pr view 2 --json body`): byte-identical to staged file except trailing newline; gate -> PASS, 0 failures, 0 warnings
- README.md and upstream_patch/README.md: gate --dupes --strict -> PASS, 0/0 each
- Published PR diff hygiene grep (LPI-, SOP-, /home/, /Users/, gho_, ghp_): 0 hits

## Code verification

- `python3 -I -B tests/run_r4.py` in both the working repo and the PR clone: PASS, 3 modes x 2 suites, identical stdout per suite, empty stderr
- New deterministic suite `tools_mode()` in tests/verify_grok_swarm.py covers: none/readonly/full argv flags, --tool-turns default 30 and explicit values, invalid mode/turns rejection, codex ignoring tools_mode, MCP swarm_manage add persistence, and DROP COLUMN schema migration with defaults

## Live smoke (receipt: TOOLS_MODE_LIVE_SMOKE_RECEIPT.json)

- Dir /tmp/grok_swarm_tools_smoke, model grok-4.7-build-fast, thinking low, --tools-mode full --tool-turns 8, max-concurrent 1
- 2 wakes, both rc=0, both workers waiting; writer used 3 CLI turns, verifier 2 (within budget 8)
- writer created check_tool.py (prints TOOL_EXEC_OK=42), ran it, posted "@verifier verified TOOL_EXEC_OK=42 in check_tool.py"
- verifier read and re-ran check_tool.py, confirmed TOOL_EXEC_OK=42, posted "[done] @coordinator TOOLS_FULL_VERIFIED"
- Independently re-run by the coordinator: `python3 check_tool.py` -> TOOL_EXEC_OK=42

## Notes

- First smoke attempt with max-concurrent 2 let the verifier wake on its assignment before the writer finished (stray [blocked] post); re-run with max-concurrent 1 produced the clean ordered transcript above. Scheduling race in the test setup, not in tools-mode.
- upstream_patch/grok-swarm.patch unchanged: swarm.rs forwards engine args verbatim, documented in upstream_patch/README.md.