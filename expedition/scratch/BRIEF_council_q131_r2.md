# Brief: `@council-q131-r2` — Blinded External R2 Re-Audit of `Track S263 / EXP-Q131` (`506` Pure-`Init` Lean Decls, STRICTLY DISK ONLY!)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Prior R1 Context (STRICTLY DISK ONLY — ZERO GitHub pushes/PRs/issues!)
- Target directory: `$HOME/Projects/expedition/track-s263-openrsi-physics-audit/pure_init_physics_theorems/`
- Prior R1 report (`NEEDS-FIX`, `P0=0 | P1=3 | P2=5`): `$HOME/Projects/expedition/verification/reports/AUDIT_S263_Q131_R1.md` (`sha256:d67abf990bd157d9fb22a709dd9fa7f9af25a3bf89ac95c5424903a3592fa705`).
- All 8 R1 findings (`P1-1..3` + `P2-1..5`) were closed (`506/506` public decls, `1,063` full-env consts, constructive `canonicalLogModel`, unconditional Pinsker & DT TUR, bivariate `Poly2D` `CommDerivRing`, `22/22` R5 controls).

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`muse`** (`muse-wonder-full-1.0`, RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + Line 1 `"SINGLE agent; 0 workflow tools"`).
- Fallback (if `muse` fails/rate-limits): **`opencode`** (`opencode-go/glm-5.3`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical R2 verification checklist (verify closure of `P1-1..3` and `P2-1..5`, verify `LogModel`/`canonicalLogModel` non-vacuity and soundness, verify `Poly2D` non-degeneracy, verify `verify_physics_theorems.py` soundness and zero regressions) and the read-only snapshot path `$HOME/.cache/aletheia-snaps/q131_r2_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/q131_r2_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s263-openrsi-physics-audit/pure_init_physics_theorems/verify_physics_theorems.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `22/22` R5 controls + live `/tmp` Lean 4.36.0 `VerifyAxioms` `506/506` + full-env `collectAxioms` `1,063` consts `0` forbidden.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s263-openrsi-physics-audit/pure_init_physics_theorems --scripts verify_physics_theorems.py --lean-audit --strict-ancestors --safety-scan --include-host-hygiene --allow-project-import PhysicsPack` -> MUST PASS (`0` findings).
3. Save full structured R2 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S263_Q131_R2.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
4. Append a concise 1-entry R2 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
6. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, closure of `8/8` R1 findings, report path + SHA-256) + `swarm_wait` in the same final turn.
