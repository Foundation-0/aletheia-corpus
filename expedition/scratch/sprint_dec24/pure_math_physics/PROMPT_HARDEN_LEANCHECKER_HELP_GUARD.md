# Hardening Task: Fail-Closed Ban on `leanchecker --help` / `-h` (17.7 GiB OOM Bug)

## Background
During a live Lean `4.37.1` verification session, running `leanchecker --help` triggered a runaway memory leak (**17.7 GiB RSS in 110s**), nearly OOM-crashing the host. `kaizen-delta-nye2` logged this as a P0 host-safety hardening requirement.

## Exact Scope (Two Files + Targeted Unit Test)
Inspect:
1. `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`
2. `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/hygiene_core.py` (and check if any sibling hook script in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/` checks shell commands for banned flags).

Make the minimal, clean, fail-closed edits:
1. In `host_resource_guard.py`: before launching any subprocess in `--exec` mode, inspect the target command list `cmd`. If `os.path.basename(cmd[0]) == "leanchecker"` (or any shell wrapper `-c` string invokes `leanchecker` with `--help` or `-h`) AND any argument is `--help` or `-h` (or matches `\bleanchecker\b[^\n;&|]*\s(--help|-h)(\s|$)`), fail-closed immediately with exit code `2` and a clear stderr message explaining the Lean `4.37.1` `leanchecker --help` OOM leak and instructing to call `leanchecker --fresh <Module>` directly.
2. In `hygiene_core.py` (or the appropriate PreToolUse command-guard module in `$PLUG/scripts/` — inspect first to find where dangerous shell commands are blocked!): add the same fail-closed check blocking `leanchecker --help` / `leanchecker -h` in shell commands, while allowing normal `leanchecker --fresh <Module>` and `leanchecker <Module>` invocations cleanly!
3. Run 3-mode R4 tests (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on:
   - Existing unit tests in `$PLUG/scripts/` (if any) + a small verification test proving:
     (a) `host_resource_guard.py --exec -- leanchecker --help` exits non-zero (`rc=2`) immediately without spawning `leanchecker`,
     (b) `host_resource_guard.py --exec -- leanchecker -h` exits non-zero (`rc=2`) immediately,
     (c) `host_resource_guard.py --exec -- sh -c "leanchecker --help"` exits non-zero (`rc=2`) immediately,
     (d) `host_resource_guard.py --exec -- /bin/echo "leanchecker --fresh Demo"` exits `0` (no false positive!),
     (e) `hygiene_core.py` / hook check blocks `leanchecker --help` & `leanchecker -h` and allows `leanchecker --fresh Demo`.
   - Run `agy plugin validate --strict` if available (or python syntax/py_compile across modified files) to confirm zero plugin breakage.
   - **CRITICAL:** NEVER actually invoke `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --help`!

## Deliverable
Write a concise receipt (`<=25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/LEANCHECKER_HELP_GUARD_RECEIPT.md` listing modified files, exact diff summary, and all 3-mode R4 test results.
