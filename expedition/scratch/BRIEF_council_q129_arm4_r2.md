# Brief: `@council-q129-arm4-r2` — Blinded External R2 Re-Audit of `Track S261 / EXP-Q129 Arm 4` (`GLGaugeTheory`)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Prior R1 Context
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/`
- Prior R1 report (`NEEDS-FIX`, `P0=0 | P1=2 | P2=13`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM4_R1.md` (`sha256:3ce1c31b5c9293ac110a5c49ad4576726ca04a771cb0ce68c055ff46fd016dce`).
- All 15 findings (`P1-01..02` + `P2-01..13`) were remediated (`315/315` Pure-Init Lean 4.36.0 decls, `4/4` sci + `25/25` neg R5, isolated `/tmp` standalone PASS).
- Verify sealed parent anchors remain untouched: `../PREREG_Q129.md` (`6bde60c6...`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`).

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`qwen`** (`qwen4-max` ONLY via `qwen` CLI — `--max-session-turns 42 --max-wall-time 900s`, explicit instruction in blinded prompt to read files in `<=450`-line slices!).
- Fallback (if `qwen` fails/rate-limits): **`opencode`** (`opencode-go/glm-5.3`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical R2 verification checklist (verify closure of `P1-01..02` and `P2-01..13`, check for any regressions in Lean/verifier/standalone mode) and the read-only snapshot path `$HOME/.cache/aletheia-snaps/q129_arm4_r2_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/q129_arm4_r2_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/verify_gl_gauge.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `4/4` sci & `25/25` neg R5 + live `/tmp` Lean 4.36.0 `VerifyAxioms` `315/315` `<= [propext, Quot.sound]`, `0` forbidden.
   - Verify isolated `/tmp` standalone copy run (`--standalone --check --test` exits `0`; `--require-expedition-anchors` exits nonzero; `--static-lean --check` exits `1`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory --scripts verify_gl_gauge.py --lean-audit --allow-project-import GLGaugeTheory --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
3. Save full structured R2 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM4_R2.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
4. Append a concise 1-entry R2 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
6. Close cleanly (`SOP-17`): `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, closure of `15/15` R1 findings, report path + SHA-256) + `swarm_wait` in the same final turn.
