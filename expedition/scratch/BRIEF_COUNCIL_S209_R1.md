# 2-CLI Non-Claude R1 Audit (`council-s209-r1`) — `Track S209` (`21/21` Pure-`Init` Lean `4.36.0` Conjectures & Heritage)

## Mission (`SOP-11` Mandatory External-CLI Verification — STRICTLY CPU-ONLY, ZERO GPU/CUDA/Claude/Muse!)
Run independent blinded 2-CLI non-Claude R1 audit (**Mistral Vibe `mistral-large-4-0`** AND **Qwen Code `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600s`** with batched `~1,000L` parallel `read_file` slices — ZERO `muse` until 2026-11-30; ZERO `claude`!) over `$HOME/Projects/expedition/track-s209-formal-conjectures-ismi/` (`ConjecturesAndHeritage.lean`, `VerifyAxioms.lean`, `verify_s209_exact.py`, `PREREG_S209.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `axiom_audit.log`) before PRs to `Foundation-0/{math0, bayt-al-hikma}`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Use parallel `read_file`-only prompt for `vibe` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell) and strictly read-only batched-slice prompt for `qwen`.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s209_r1_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`018a0116...`), `--check --live-lean RC=0` (`lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `21/21` zero-axiom theorems), `20/20` R5, `183/183` mutate, and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s209-formal-conjectures-ismi" --lean-audit --allow-project-import ConjecturesAndHeritage --scripts --safety-scan --include-host-hygiene` (NEVER `-I`!).
- Audit all `21` Lean theorems for real mathematical soundness (non-vacuous hypotheses, real Sidon/Singer, `C1a`/`OQP`, `LuminaBench +4`, Al-Karajī, Al-Samaw'al, Ibn al-Haytham `denom=30` structural proofs) plus exact Python verifier (`PREREG` binding, strict JSON, `bool==int`, static vs `--live-lean` honesty, report parity).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S209-CONJECTURES-HERITAGE-R1.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (read fresh tail right before appending, verify prefix SHA-256 preserved verbatim, `audit-check` PASS on report + tail).
- Keep worker context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, `21/21` zero-axiom status, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
