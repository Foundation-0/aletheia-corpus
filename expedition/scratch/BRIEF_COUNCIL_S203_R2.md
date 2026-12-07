# 2-CLI Non-Claude R2 Re-Audit (`council-s203-r2`) — `Track S203` (`35/35` Pure-`Init` Lean `4.36.0`)

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude!)
Run independent blinded 2-CLI non-Claude R2 re-audit (**Muse Code `muse-wonder-full-1.0`** AND **Mistral Vibe `mistral-large-4-0`**) over `$HOME/Projects/expedition/track-s203-petersen-lean/` verifying closure of ALL `4H + 9M + 6L` from `AUDIT-S203-PETERSEN-LEAN-R1.md` (`1c6ff54a...`) before PR to `Foundation-0/math0`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **HARD NO-CLAUDE RULE:** ZERO `claude` calls. Use strictly **Muse Code** (`muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <SNAP> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`) AND **Mistral Vibe** (`$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` with parallel `read_file`-only instructions, forbidding bash/shell).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal IDs in prompts! Prepend `"Work strictly as a SINGLE agent; NEVER invoke workflow/subagent delegation tools"` + concise file/section guide to Muse prompt.
- **Snapshot:** Stage ONE clean read-only snapshot `$HOME/.cache/aletheia-snaps/s203_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`). Delete cleanly (`chmod -R u+w`, `rm -rf`, `rmdir`) after verdicts!
- Verify baseline `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` (`e1b8a235...`), `--check --live-lean RC=0` (`35/35` zero-axiom theorems via `leanchecker --fresh`), `--test` (`25/25` R5), and `aletheia audit-check --lean-audit --scripts --safety-scan --include-host-hygiene` locally.
- Verify ALL `H1..H4`, `M1..M9`, `L1..L6` closures cleanly (`dcPolyOpt_sound`/`p10_colorings_exact`, `W9 orbit97`, ordered `VerifyAxioms` + `35x dummy` R5, `C_5` peeling + blossom).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/verification/reports/AUDIT-S203-PETERSEN-LEAN-R2.md` (`0` `unix_home_path` leaks).
- Append concise permanent entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` using `flock` or fresh tail read right before append so concurrent audit logs never collide; verify prefix SHA-256 preserved verbatim and `audit-check` PASS on report + tail.
- Keep worker context `< 250K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`PASS`/`NEEDS-FIX`, `H/M/L`, R1 `4H+9M` closure count, `35/35` zero-axiom status, report SHA-256, snap cleanup proof) AND call `swarm_wait` in the same final turn!
