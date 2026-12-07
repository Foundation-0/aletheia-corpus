# Brief: `@council-s264-r2` — Blinded External R2 Re-Audit of `Track S264` (`NimbusSheaf`, `435` Pure-`Init` Lean 4.36.0 Decls)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Prior R1 Context
- Target directory: `$HOME/Projects/expedition/track-s264-nimbus-sheaf-lean/`
- Prior R1 report (`NEEDS-FIX`, `P0=0 | P1=1 | P2=6`): `$HOME/Projects/expedition/verification/reports/AUDIT_S264_NIMBUS_SHEAF_R1.md` (`sha256:741be5336baa0a940516618d690582dc7453e3cbc5f9701db9d80a6716a6275a`).
- All `7/7` R1 findings (`P1-1` Unicode decl capture `435/435` + `P2-1..6`) were closed (`31/31` R5, `742/742` full-env `collectAxioms`, `18/18` pins, `0/14` internal IDs in standalone copy).

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, ZERO bash!).
- Fallback (if `vibe` fails/rate-limits): **`muse`** (`muse-wonder-full-1.0`, RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + Line 1 `"SINGLE agent; 0 workflow tools"`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical R2 verification checklist (confirm closure of `P1-1` & `P2-1..6` and zero new regressions) and the read-only snapshot path `$HOME/.cache/aletheia-snaps/s264_r2_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/s264_r2_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s264-nimbus-sheaf-lean/verify_nimbus_sheaf.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `31/31` R5 + live `/tmp` Lean 4.36.0 `VerifyAxioms` `435/435` + full-env `collectAxioms` `742/742` `0` forbidden + `18/18` pins.
   - Verify isolated `/tmp` standalone copy run (`--standalone --generate/--check --test` RC=0, `0` internal IDs, `--require-expedition-anchors` RC=2, `--static-lean --check/--test` RC=1, `audit-check` PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s264-nimbus-sheaf-lean --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
3. Save full structured R2 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S264_NIMBUS_SHEAF_R2.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
4. Append a concise 1-entry R2 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
6. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, closure of `7/7` R1 findings, report path + SHA-256) + `swarm_wait` in the same final turn.
