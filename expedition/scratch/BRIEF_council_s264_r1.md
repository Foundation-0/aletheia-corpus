# Brief: `@council-s264-r1` — Blinded External R1 Audit of `Track S264` (`NimbusSheaf`, `432` Pure-`Init` Lean 4.36.0 Decls)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Scope
- Target directory: `$HOME/Projects/expedition/track-s264-nimbus-sheaf-lean/`
- Scope: `432` Pure-`Init` Lean 4.36.0 public decls (`298` thms: `RatQ` `268/185`, `NimbusVietaCollapse` `63/44`, `CellularSheafNormality` `60/42`, `StepanovWeilToy` `41/27`), `VerifyAxioms.lean`, `lakefile.toml`, `verify_nimbus_sheaf.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, R5 controls (`4` sci + `26` neg).

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, ZERO bash!).
- Fallback (if `vibe` fails/rate-limits): **`muse`** (`muse-wonder-full-1.0`, RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + Line 1 `"SINGLE agent; 0 workflow tools"`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical mathematical & verifier audit checklist and the read-only snapshot path `$HOME/.cache/aletheia-snaps/s264_r1_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/s264_r1_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s264-nimbus-sheaf-lean/verify_nimbus_sheaf.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `4/4` sci & `26/26` neg R5 + live `/tmp` Lean 4.36.0 `VerifyAxioms` `432/432` + full-env `collectAxioms` `742/742` `0` forbidden + `18/18` live kernel pins.
   - Verify isolated `/tmp` standalone copy run (`--standalone --generate/--check --test` RC=0, `0` internal IDs, `--require-expedition-anchors` RC=2, `--static-lean --check` RC=1, `audit-check` PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s264-nimbus-sheaf-lean --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
3. Instruct the blinded external auditor to check deeply for:
   - Mathematical soundness, non-vacuity, zero tautologies (`X-X=0`/`rfl`), zero overclaims (especially verifying `StepanovWeilToy` stays strictly scoped to finite algebraic Gram/determinant models and makes ZERO claim of full RH; verifying `NimbusVietaCollapse` is genuinely general & clean-room; verifying `CellularSheafNormality` PSD/normality + directed non-normal shear witness + circulant holonomy are non-trivial).
   - Any verifier/AST/Lean-lexer/strict-JSON/`O_NOFOLLOW`/symlink/standalone-export bypasses or prose mismatches.
4. Save full structured R1 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S264_NIMBUS_SHEAF_R1.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
5. Append a concise 1-entry R1 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
7. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, blockers if any, report path + SHA-256) + `swarm_wait` in the same final turn.
