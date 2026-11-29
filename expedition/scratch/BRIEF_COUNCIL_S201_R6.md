# 2-CLI Non-Claude R6 Final Sign-Off Audit (`council-s201-r6`) — `Track S201` (`research_dag.py`)

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude, ZERO Muse!)
Run independent blinded 2-CLI non-Claude R6 sign-off audit (**Mistral Vibe `mistral-large-4-0`** AND **Qwen Code `qwen -m qwen4-max --approval-mode plan --chat-recording=false --max-wall-time 600s`** — ZERO `muse` until 2026-11-30; ZERO `claude`!) over `$HOME/Projects/expedition/track-s201-research-dag/` verifying closure of `R5-H1..H2` + `R5-M1..M5` from `AUDIT-S201-RESEARCH-DAG-R5.md` (`95097d2f...`) via universal `NFKC + Cf` + Law-4 scope boundary before PR to `Foundation-0/aletheia`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Use parallel `read_file`-only prompt for `vibe` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell) and strictly read-only prompt for `qwen`.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s201_r6_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`d85f0c64...`), `unittest` (`17/17`), `64/64` R5 must-fail, `352/352` mutate, `aletheia audit-check --safety-scan --include-host-hygiene`, and ALL `R5-H1..H2` & `R5-M1..M5` closures.

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R6.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (read fresh tail right before appending, verify prefix SHA-256 preserved verbatim, `audit-check` PASS on report + tail).
- Keep worker context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, R5 `2H+5M` closure count, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
