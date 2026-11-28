# Worker Brief: `council-s191-r6` — Final R6 External 2-CLI Non-Claude Closure Audit of Track S191 (`R5-M1` + `R5-M2` Unified Normalizer & Wrapper Ban)

## Strict Rules
- **CPU-ONLY READ-ONLY FINAL CLOSURE AUDIT.** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s192`, `track-s193`, `track-s194`, `track-s195`, or `track-s196`.
- **NO CLAUDE:** Use ONLY non-Claude external CLIs: **`muse`** (`muse-wonder-full-1.0`, `muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <SNAP> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`, prepend `"Work strictly as a SINGLE agent; NEVER invoke workflow/subagent delegation tools"` + section guide) AND **`vibe`** (`$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell, parallel `read_file`-only prompt + section guide).
- **CLEAN PROMPT:** NEVER leak model/vendor/tier/CLI names inside audit prompts (log provenance only in the report and `AUDIT_LOG.md`).
- **Snapshot Discipline:** Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r6` (`PYTHONDONTWRITEBYTECODE=1`), verify `R5-M1` + `R5-M2` closures (from `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R5.md`) and zero regressions across `$HOME/Projects/expedition/track-s191-luminabench-exact/`, run deterministic verification (`3x -I` `test_s191_exact.py` and `s191_verify_all.py --json` + `--json --live-lean`, live `Lean 4.36.0` compile on `LuminaBenchPureInitCompanion.lean`, `aletheia audit-check --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`), then **`chmod -R u+w` and DELETE the snapshot** before posting verdict!

## Output & Mandatory Completion Handoff (`SOP-17`)
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R6.md` (with `sha256sum` & `SNAP_DELETED=1`).
- Append audit verdict row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` and call `swarm_wait` in the **same final turn**!
