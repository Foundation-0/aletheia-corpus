# 2-CLI Non-Claude R8 Final Sign-Off Audit (`council-s201-r8`) — `Track S201` (`research_dag.py` Strict Printable-ASCII Allowlist)

## Mission (`SOP-11` Mandatory External-CLI Verification — STRICTLY CPU-ONLY, ZERO GPU/CUDA/Claude/Muse!)
Run independent blinded 2-CLI non-Claude R8 sign-off audit (**Mistral Vibe `mistral-large-4-0`** AND **Qwen Code `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600s`** with batched `~1,000L` parallel `read_file` slices per Kaizen #48 — ZERO `muse` until 2026-11-30; ZERO `claude`!) over `$HOME/Projects/expedition/track-s201-research-dag/` verifying permanent closure of `R7-H1` + `R7-M1..M3` from `AUDIT-S201-RESEARCH-DAG-R7.md` (`3e2cd886...`) before PR to `Foundation-0/aletheia`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Use parallel `read_file`-only prompt for `vibe` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell) and strictly read-only batched-slice prompt for `qwen`.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s201_r8_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`b23c195c...`), `unittest` (`19/19`), `71/71` R5+R7 must-fail, `358/358` mutate, `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check ... --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!), and ALL `R7-H1`, `R7-M1..M3` closures.

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R8.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (read fresh tail right before appending, verify prefix SHA-256 preserved verbatim, `audit-check` PASS on report + tail).
- Keep worker context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, R7 `1H+3M` closure count, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
