# Worker Brief: `council-s192-r3` — Final R3 External 2-CLI Non-Claude Closure Audit of Track S192 (`EXP-Q84c`: Portals 231–233)

## Strict Rules
- **CPU-ONLY READ-ONLY FINAL CLOSURE AUDIT.** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s191`, or `track-s193`.
- **NO CLAUDE:** Use ONLY non-Claude external CLIs: **`muse`** (`muse-wonder-full-1.0`, `muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <SNAP> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`, prepend `"Work strictly as a SINGLE agent; NEVER invoke workflow/subagent delegation tools"` + section guide) AND **`vibe`** (`$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell, parallel `read_file`-only prompt + section guide).
- **CLEAN PROMPT:** NEVER leak model/vendor/tier/CLI names inside audit prompts (log provenance only in the report and `AUDIT_LOG.md`).
- **Snapshot Discipline:** Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s192_audit/r3` (`PYTHONDONTWRITEBYTECODE=1`), verify ALL `14/14` R2 closures (`R2-H1..H3`, `R2-M1..M6`, `R2-L1..L5` from `$HOME/Projects/expedition/verification/reports/AUDIT-S192-P231-MATH-R2.md`) and verify zero regressions in `$HOME/Projects/expedition/track-s192-p231-exact-math/`, run deterministic verification (`3x -I` on `test_s192_exact.py` and `s192_verify_all.py --json` + `--live-lean --json`, live `Lean 4.36.0` compile on `S192ExactCompanion.lean`, `aletheia audit-check --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`), then **`chmod -R u+w` and DELETE the snapshot** before posting verdict!

## Output & Mandatory Completion Handoff (`SOP-17`)
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT-S192-P231-MATH-R3.md` (with `sha256sum` & `SNAP_DELETED=1`).
- Append audit verdict row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` and call `swarm_wait` in the **same final turn**!
