# 2-CLI Non-Claude R5 Final Re-Audit (`council-s201-r5`) — `Track S201` (`research_dag.py`)

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude, ZERO Muse!)
Run independent blinded 2-CLI non-Claude R5 re-audit (**Mistral Vibe `mistral-large-4-0`** AND **Qwen Code `qwen -m qwen4-max --approval-mode plan --chat-recording=false --max-wall-time 600s`** — fallback if `qwen` rate-limits: `opencode run -m opencode-go/deepseek-v4-pro` or `hermes`; ZERO `muse` until 2026-11-30; ZERO `claude`!) over `$HOME/Projects/expedition/track-s201-research-dag/` verifying closure of ALL `1H + 3M` from `AUDIT-S201-RESEARCH-DAG-R4.md` (`f83a4fd4...`) before PR to `Foundation-0/aletheia`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Use parallel `read_file`-only prompt for `vibe` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell) and strictly read-only prompt for `qwen`.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s201_r5_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`d09224e1...`), `unittest` (`16/16`), `57/57` R5 must-fail, `346/346` mutate, `aletheia audit-check --safety-scan --include-host-hygiene`, and ALL `R4-H1`, `R4-M1..M3` closures.

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R5.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (read fresh tail right before appending, verify prefix SHA-256 preserved verbatim, `audit-check` PASS on report + tail).
- Keep worker context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, R4 `1H+3M` closure count, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
