# 2-CLI Non-Claude R2 Re-Audit (`council-s201-r2`) — `Track S201` (`research_dag.py`)

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude!)
Run independent blinded 2-CLI non-Claude R2 re-audit (**Muse Code `muse-wonder-full-1.0`** AND **Mistral Vibe `mistral-large-4-0`**) over `$HOME/Projects/expedition/track-s201-research-dag/` verifying closure of ALL `7H + 8M + 6L` from `AUDIT-S201-RESEARCH-DAG-R1.md` (`25d7ee4a...`) and searching for any remaining bypasses before PR to `Foundation-0/aletheia`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **HARD NO-CLAUDE RULE:** ZERO `claude` calls. Use strictly **Muse Code** (`muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <SNAP> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`) AND **Mistral Vibe** (`$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` with parallel `read_file`-only instructions, forbidding bash/shell).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Prepend `"Work strictly as a SINGLE agent; NEVER invoke workflow/subagent delegation tools"` + concise file/section guide to Muse prompt.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s201_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`64e4ee36...`), `unittest`, and `aletheia audit-check --safety-scan --include-host-hygiene` locally.
- Verify every R1 item (`H1..H7`, `M1..M8`, `L1..L6`) is genuinely closed with zero new regressions.

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R2.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (read tail right before appending, verify prefix SHA-256 preserved verbatim, `audit-check` PASS on report + tail).
- Keep worker context `< 280K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, R1 `7H+8M` closure count, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
