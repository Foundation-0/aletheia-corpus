# 2-CLI Non-Claude R4 Final Re-Audit (`council-s201-r4`) — `Track S201` (`research_dag.py`)

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude, ZERO Muse!)
Run independent blinded 2-CLI non-Claude R4 re-audit (**Mistral Vibe `mistral-large-4-0`** AND **Qwen Code `qwen -m qwen4-max --approval-mode plan --chat-recording=false`** — fallback if `qwen` rate-limits: `opencode run -m opencode-go/deepseek-v4-pro` or `opencode-go/gpt-6-luna`; do NOT call `muse` since weekly quota is 429 until 2026-11-30; ZERO `claude`!) over `$HOME/Projects/expedition/track-s201-research-dag/` verifying closure of ALL `2H + 7M` from `AUDIT-S201-RESEARCH-DAG-R3.md` (`8f88f3f2...`) before PR to `Foundation-0/aletheia`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Use parallel `read_file`-only prompt for `vibe` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell) and strictly read-only prompt for `qwen`/`opencode`.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s201_r4_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`51e117d9...`), `unittest` (`15/15`), `53/53` R5 must-fail, `aletheia audit-check --safety-scan --include-host-hygiene`, and ALL `R3-H1..H2`, `R3-M1..M7` closures.

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R4.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` using `flock` or fresh tail read right before append so concurrent audit logs never collide; verify prefix SHA-256 preserved verbatim and `audit-check` PASS on report + tail.
- Keep worker context `< 250K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, R3 `2H+7M` closure count, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
