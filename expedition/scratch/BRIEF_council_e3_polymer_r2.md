# Brief: `@council-e3-polymer-r2` — Blinded External R2 Re-Audit of `Q129-Arm3-E PolymerLean` (`400` Pure-`Init` Lean 4.36.0 Decls)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Prior R1 Context
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/`
- Prior R1 report (`NEEDS-FIX`, `P0=0 | P1=1 | P2=8`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_E3_POLYMER_R1.md` (`sha256:941aebd7f4985b6fc3ea512f9d2b1ae81a4a6e1b8d853a38d5e58ec1462008ad`).
- All 9 R1 findings (`P1-1` + `P2-1..8`) were closed (`400/400` public decls, `266` thms, `640/640` full-env `collectAxioms`, `18/18` live kernel pins, non-tautological `patchPrefixValues` + `d=2` witness, asymmetric regrouping shift `-275/168 != 0`).
- Verify sealed parent anchors untouched: `../PREREG_Q129.md` (`6bde60c6`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`).

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`opencode`** (`opencode-go/glm-5.3` — 20x ZDR flat, RO audit).
- Fallback (if `opencode` fails/rate-limits): **`muse`** (`muse-wonder-full-1.0`, RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + Line 1 `"SINGLE agent; 0 workflow tools"`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical R2 verification checklist (verify closure of `P1-1` non-tautological FP prefix patch & `P2-1..8`, verify zero new regressions across Lean/verifier/standalone export) and the read-only snapshot path `$HOME/.cache/aletheia-snaps/e3_polymer_r2_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/e3_polymer_r2_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/verify_polymer_lean.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `4/4` sci & `28/28` neg R5 + live `/tmp` Lean 4.36.0 `VerifyAxioms` `400/400` + full-env `collectAxioms` `640/640` `0` forbidden + `18/18` live kernel pins.
   - Verify isolated `/tmp` standalone copy run (strip `PREREG_Q129_ARM4B_POLYMER.md`, `--standalone --generate/--check --test` RC=0, `0` internal IDs, `--require-expedition-anchors` RC=2, `--static-lean --generate --check` RC=1, `audit-check` PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean --scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
3. Save full structured R2 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_E3_POLYMER_R2.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
4. Append a concise 1-entry R2 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
6. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, closure of `9/9` R1 findings, report path + SHA-256) + `swarm_wait` in the same final turn.
