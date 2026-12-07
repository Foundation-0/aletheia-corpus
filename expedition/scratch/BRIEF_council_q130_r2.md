# Brief: `@council-q130-r2` — Blinded External R2 Re-Audit of `Track S262 / EXP-Q130` (`152` Lean Decls + `sm_86` SASS Auditor)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Prior R1 Context
- Target directory: `$HOME/Projects/expedition/track-s262-sass-everystate-verifier/`
- Prior R1 report (`NEEDS-FIX`, `P0=0 | P1=1 | P2=7`): `$HOME/Projects/expedition/verification/reports/AUDIT_S262_Q130_R1.md` (`sha256:45b9bfc84014487bd72c817a70593f09e132d0e0672f20d735210bfb8fcbbe59`).
- All 8 findings (`P1-1` `mut5_reachable_from_init` + `P2-1..7`) were remediated (`152/152` Pure-Init Lean 4.36.0 decls, `23/23` R5 controls).

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, ZERO bash!).
- Fallback (if `vibe` fails/rate-limits): **`opencode`** (`opencode-go/glm-5.3`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical audit checklist (including verifying closure of prior findings `P1-1` & `P2-1..7` and hunting for any regressions) and the read-only snapshot path `$HOME/.cache/aletheia-snaps/q130_r2_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/q130_r2_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s262-sass-everystate-verifier/audit_sass_workqueue.py --check --test` (or the exact main verifier filename in target dir — check `ls` first!) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `23/23` R5 controls + live `/tmp` Lean 4.36.0 `VerifyAxioms` `152/152` `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s262-sass-everystate-verifier --lean-audit --allow-project-import S262WorkQueue --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> MUST PASS (`0` findings).
3. Save full structured R2 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S262_Q130_R2.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
4. Append a concise 1-entry R2 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
6. Close cleanly (`SOP-17`): `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, closure of `P1-1`+`P2-1..7`, report path + SHA-256) + `swarm_wait` in the same final turn.
