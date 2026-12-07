# 2-CLI Non-Claude R2 Final Audit (`council-s208-r2`) — `Track S208` (`20/20` Pure-`Init` Lean `4.36.0` `cmHC` + Al-Kāshī + CRT)

## Mission (`SOP-11` Mandatory External-CLI Verification — STRICTLY CPU-ONLY, ZERO GPU/CUDA/Claude/Muse!)
Run independent blinded 2-CLI non-Claude R2 re-audit (**Mistral Vibe `mistral-large-4-0`** AND **Qwen Code `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600s`** with batched `~1,000L` parallel `read_file` slices — ZERO `muse` until 2026-11-30; ZERO `claude`!) over `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/` verifying closure of ALL `S208-H1 + S208-M1..M8 + S208-L1..L8` from `AUDIT-S208-CMHC-KASHI-CRT-R1.md` (`7ff7efcb...`) before PRs to `Foundation-0/{math0, bayt-al-hikma}`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Use parallel `read_file`-only prompt for `vibe` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell) and strictly read-only batched-slice prompt for `qwen`.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s208_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`eca38097...`), `--check --live-lean RC=0` (`lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `20/20` zero-axiom theorems), `24/24` R5, `194/194` mutate, and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s208-cmhc-kashi-crt" --lean-audit --allow-project-import ContractiveBirkhoffAndCRT --scripts --safety-scan --include-host-hygiene` (NEVER `-I`!).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S208-CMHC-KASHI-CRT-R2.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` using `flock` or fresh tail read right before append so concurrent audit logs (`council-s209-r1`) never collide; verify prefix SHA-256 preserved verbatim and `audit-check` PASS on report + tail.
- Keep worker context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, R1 `1H+8M` closure count, `20/20` zero-axiom status, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
