# Worker Brief: `council-s191-r3` — Final R3 External 2-CLI Non-Claude Closure Audit of Track S191 (`EXP-Q85e` + `EXP-Q85c`, LuminaBench Exact Oracles & Spec/Proof Referee)

## Strict Rules
- **CPU-ONLY READ-ONLY FINAL CLOSURE AUDIT.** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190`, `track-s192`, or `track-s193`.
- **NO CLAUDE:** Use ONLY non-Claude external CLIs: **`muse`** (`muse-wonder-full-1.0`, `muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <SNAP> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`, prepend `"Work strictly as a SINGLE agent; NEVER invoke workflow/subagent delegation tools"` + section guide) AND **`vibe`** (`$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, forbid bash/shell, parallel `read_file`-only prompt + section guide).
- **CLEAN PROMPT:** NEVER leak model/vendor/tier/CLI names inside audit prompts (log provenance only in the report and `AUDIT_LOG.md`).
- **Snapshot Discipline:** Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s191_audit/r3` (`PYTHONDONTWRITEBYTECODE=1`), verify ALL `13/13` R2 closures (`R2-H1..H3`, `R2-M1..M5`, `R2-L1..L5` from `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R2.md`) and verify zero regressions in `$HOME/Projects/expedition/track-s191-luminabench-exact/`, run deterministic verification (`3x -I` on `test_s191_exact.py` and `s191_verify_all.py --json` + `--json --live-lean`, live `Lean 4.36.0` compile on `LuminaBenchPureInitCompanion.lean`, `aletheia audit-check --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`), then **`chmod -R u+w` and DELETE the snapshot** before posting verdict!

## Specific R3 Verification Targets
1. Verify **`R2-H1`** (literal-preserving lexer/parity/kernel harness: `decode "hard_target"` vs `"easy"` fails both static + live Lean), **`R2-H2`** (`open ... in` & `private`/`protected`/`noncomputable` rejection on main theorem), **`R2-H3`** (symmetric `_FORBIDDEN_DIRECTIVES` on `Spec.lean`, incl. honest accounting of upstream `set_option autoImplicit false`!).
2. Verify **`R2-M1..M5`** (dotted `namespace A.B` + `mutual...end`, `import Lean*`/`throwErrorAt`/`logInfoAt`, legacy `@[simp]` vacuity, strict table separator + multi-verdict rejection, exact `#check` span + `meta.json["axioms"]` allowlist) and **`R2-L1..L5`** (`0` cross-file `AST_DUP_DEF`, Greek uppercase confusables, `54/54` adversarial attacks).
3. Confirm `STAGE1_VERDICT.json` (`e497c7d1...`) vs `S191_REPORT.md` (`2f1c0f12...`) exact numeric parity, `0` leaks, `0` bare asserts, `3x -I` bit-identical hashes, and clear verdict on PR-readiness for `Foundation-0/aletheia` & `Foundation-0/math0`.

## Output & Mandatory Completion Handoff (`SOP-17`)
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT-S191-LUMINABENCH-R3.md` (with `sha256sum` & `SNAP_DELETED=1`).
- Append audit verdict row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` and call `swarm_wait` in the **same final turn**!
