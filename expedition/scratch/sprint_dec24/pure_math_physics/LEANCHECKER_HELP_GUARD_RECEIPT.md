# LEANCHECKER_HELP_GUARD_RECEIPT — fail-closed ban on `leanchecker --help`/`-h` (Lean 4.37.1 17.7 GiB OOM)

## Modified files
1. `~/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`
   - New: `_LEANCHECKER_HELP_RE` (`\bleanchecker\b[^\n;&|]*\s(--help|-h)(\s|$)`), `_SHELL_WRAPPER_BASENAMES`, `_LEANCHECKER_HELP_OOM_MSG`, and helper `_leanchecker_help_oom_message(cmd)`.
   - `main()` `--exec` branch: raises `HostResourceGuardError("LEANCHECKER_HELP_OOM", ...)` immediately after the `MISSING_EXEC_COMMAND` check — before any lock acquisition or subprocess spawn. Direct `leanchecker` argv (basename match + `--help`/`-h` arg) and shell-wrapper (`sh`/`bash`/`dash`/`zsh`/`ksh`) args matching the regex are refused; exit code 2, stderr explains the 17.7 GiB/110s leak and says to call `leanchecker --fresh <Module>`.
2. `~/.gemini/config/plugins/aletheia-research/hooks/hygiene_core.py` (live PreToolUse core, loaded via `_core_loader.py`)
   - New: `check_leanchecker_help(cmd)` — segment-parsed ban (recurses into `sh -c`/`eval` inline code and `$(...)`/backtick subs) so `leanchecker --fresh <Module>` / `leanchecker <Module>` stay allowed.
   - Wired into `classify_command()` (the H2 dangerous-shell-command block point used by `context_hygiene_pre.py` for `run_command`): returns a `[HYGIENE-LEANCHECKER-HELP BLOCKED]` violation.
3. New test: `~/.gemini/config/plugins/aletheia-research/tests/test_leanchecker_help_guard.py` (10 tests; uses a PATH-first marker stub named `leanchecker` — the real binary is NEVER invoked; banned cases assert the marker file was not created).

## 3-mode R4 results (`-I -B` / `-I -O -B` / `-I -B -W error`) — all identical
- New test `test_leanchecker_help_guard.py`: 10/10 OK in all 3 modes. Covers (a) `leanchecker --help` rc=2, (b) `leanchecker -h` rc=2, (c) `sh -c "leanchecker --help"` rc=2 (all instant, no spawn), (d) `/bin/echo "leanchecker --fresh Demo"` rc=0 (no false positive), (e) hygiene_core blocks `--help`/`-h` (incl. absolute path, `sh -c`, `bash -c`, `--fresh Demo --help`) and allows `--fresh Demo` / `Demo` / echo.
- Literal CLI re-check: `python3 -I -B host_resource_guard.py --exec -- leanchecker --help` → rc=2 `ERROR[LEANCHECKER_HELP_OOM]`; same for `-h` and `sh -c "leanchecker --help"`.
- Existing `tests/test_host_resource_guard.py`: 12/12 OK ×3 modes. `scripts/test_portal_author_pagination.py`: 5/5 OK ×3 modes.
- Built-in `host_resource_guard.py --self-test`: passed=true, r4_parity=true, identical canonical sha256 `834e79af…5d63b7` ×3 modes.
- `tests/test_context_hygiene.py`: 69/70 OK ×3 modes; 1 PRE-EXISTING unrelated failure (`test_routing_guards_cli_and_unit`: stale expectation that `hermes tencent/hy4-flash:free` is allowed, but `ext_worker_run.py` routing guard retires it per LPI-346 — file untouched by this change).
- `agy plugin validate --strict`: passed (skills 1 · rules 4 · hooks 6 · mcpServers 1). `py_compile` clean on all 3 files; no `__pycache__` left in plugin tree.

## Notes
- Hygiene-hook enforcement point is `classify_command` (coordinator-enforced `run_command` path); the `host_resource_guard.py --exec` ban is unconditional and role-independent.
- Real `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker` was never executed during testing.
