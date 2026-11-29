# 2-CLI Non-Claude R1 Audit (`council-s208-r1`) — `Track S208` (`cmHC` + Al-Kāshī `1/625` + `OS2-Xe` INT8 CRT)

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude, ZERO Muse!)
Run independent blinded 2-CLI non-Claude R1 audit (**Mistral Vibe `mistral-large-4-0`** AND **Qwen Code `qwen -m qwen4-max --approval-mode plan --chat-recording=false --max-wall-time 600s`** — ZERO `muse` until 2026-11-30; ZERO `claude`!) over `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/` (`ContractiveBirkhoffAndCRT.lean`, `VerifyAxioms.lean`, `verify_s208_exact.py`, `PREREG_S208.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `axiom_audit.log`) before PRs to `Foundation-0/{math0, bayt-al-hikma}` and `Moissanite-Labs/silikernels`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Use parallel `read_file`-only prompt for `vibe` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell) and strictly read-only prompt for `qwen`.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s208_r1_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`88485f4a...`), live `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` (`20/20` zero-axiom theorems), `24/24` R5, `163/163` mutate, and `aletheia audit-check --lean-audit --scripts --safety-scan --include-host-hygiene` locally.
- Check all `20` Lean theorems for real mathematical soundness (non-vacuous hypotheses, real Birkhoff / Krasnosel'skii-Mann `3/8` / Al-Kāshī `1/625` / coprime CRT proofs), plus exact Python verifier (`bool==int`, strict JSON, `PREREG` binding, `--check` report parity, BF16 ABFT vs CRT+Freivalds fairness).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S208-CMHC-KASHI-CRT-R1.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (read fresh tail right before appending, verify prefix SHA-256 preserved verbatim, `audit-check` PASS on report + tail).
- Keep worker context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, `20/20` zero-axiom status, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
