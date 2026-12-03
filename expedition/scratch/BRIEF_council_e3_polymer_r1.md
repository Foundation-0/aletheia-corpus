# Brief: `@council-e3-polymer-r1` — Blinded External R1 Audit of `Q129-Arm3-E PolymerLean` (`393` Pure-`Init` Lean 4.36.0 Decls)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Scope
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/`
- Scope: `393` Pure-`Init` Lean 4.36.0 declarations (`264` thms: `FieldQ` `228/181`, `NonergodicBeliefSimplex` `45/20`, `AffineBiasCollapse` `24/13`, `PrefixAttentionBypass` `23/9`, `PeriodicHarmonicQuantizationWarp` `73/41`), `VerifyAxioms.lean`, `lakefile.toml`, `verify_polymer_lean.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, R5 controls (`4` sci + `28` neg).
- Verify sealed parent anchors untouched: `../PREREG_Q129.md` (`6bde60c6`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`).

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`opencode`** (`opencode-go/glm-5.3` — 20x ZDR flat, RO audit).
- Fallback (if `opencode` fails/rate-limits): **`muse`** (`muse-wonder-full-1.0`, RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + Line 1 `"SINGLE agent; 0 workflow tools"`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical mathematical & verifier audit checklist and the read-only snapshot path `$HOME/.cache/aletheia-snaps/e3_polymer_r1_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/e3_polymer_r1_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/verify_polymer_lean.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `4/4` sci & `28/28` neg R5 + live `/tmp` Lean 4.36.0 `VerifyAxioms` `393/393` + full-env `collectAxioms` `633/633` `0` forbidden + `16/16` live kernel-pinned milestone types.
   - Verify isolated `/tmp` standalone run (strip any internal prereg file, run `--standalone --generate/--check --test` RC=0, `--require-expedition-anchors` RC=2, `--static-lean --check` RC=1, `audit-check` PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean --scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
3. Instruct the blinded external auditor to check deeply for:
   - Mathematical soundness, non-vacuity, zero degenerate hypotheses, zero tautologies in all 4 theorem modules (`NonergodicBeliefSimplex`, `AffineBiasCollapse`, `PrefixAttentionBypass`, `PeriodicHarmonicQuantizationWarp`) + `FieldQ`.
   - Any verifier/AST/Lean-lexer/strict-JSON/`O_NOFOLLOW`/symlink/standalone-export bypasses or prose mismatches in `STAGE1_REPORT.md` / `README.md`.
   - Readiness for public `Moissanite-Labs/transverse-interp` + `Foundation-0/continuum` + `Foundation-0/ground0` Wave C3 (`4,666 -> 5,059` decls!).
4. Save full structured R1 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_E3_POLYMER_R1.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
5. Append a concise 1-entry R1 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
7. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, blockers if any, report path + SHA-256) + `swarm_wait` in the same final turn.
