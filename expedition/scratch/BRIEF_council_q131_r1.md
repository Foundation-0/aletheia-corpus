# Brief: `@council-q131-r1` — Blinded External R1 Audit of `Track S263 / EXP-Q131` Physics Theorem Pack

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Scope (STRICTLY DISK ONLY — ZERO GitHub pushes/PRs/issues!)
- Target directory: `$HOME/Projects/expedition/track-s263-openrsi-physics-audit/pure_init_physics_theorems/`
- Scope: `409` Pure-`Init` Lean 4.36.0 physics declarations (`RatQ`, `TangentAlgebra`, `Bogomolny`, `LogBounds`, `CycleRate`), `VerifyAxioms.lean`, `lakefile.toml`, Python verifier, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, R5 controls.

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`muse`** (`muse-wonder-full-1.0`, RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + Line 1 `"SINGLE agent; 0 workflow tools"`).
- Fallback (if `muse` errors/rate-limits): **`opencode`** (`opencode-go/glm-5.3`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the mathematical/verification audit criteria and the read-only snapshot path `$HOME/.cache/aletheia-snaps/q131_r1_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/q131_r1_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on the target (with `PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target files, ZERO `.lake`/`__pycache__` left behind):
   - `3x` `python3 -I -B <verifier> --check --test` (verify bit-identical output + `STAGE1_VERDICT.json` parity + `16/16` R5 controls + live `/tmp` Lean 4.36.0 `VerifyAxioms` `409/409` `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s263-openrsi-physics-audit/pure_init_physics_theorems --lean-audit --strict-ancestors --safety-scan --include-host-hygiene --allow-project-import PhysicsPack`
3. Instruct the blinded external auditor to check deeply for:
   - Vacuity, tautology, degenerate domain, or baked-in assumption bugs in `TangentAlgebra`, `Bogomolny` (1D BPS & 2D Abelian-Higgs `CommDerivRing`), `LogBounds` (Padé/atanh `log 2/3/9`, Gibbs/Pinsker/Jeffreys), and `CycleRate` (CT TUR, `n>=2` ring `pi` uniqueness, Schnakenberg/Kolmogorov, discrete-time factor-2 TUR counterexample `96/125 < 32/25`).
   - Verifier / Lean lexer / AST / strict-JSON / `O_NOFOLLOW` / `lakefile.toml` / `VerifyAxioms.lean` bypasses or mismatches between prose in `STAGE1_REPORT.md` and actual Lean theorem statements.
   - Any missing edge cases or `P0`/`P1`/`P2` issues needed for `Foundation-0/ground0` Wave C registration readiness.
4. Save full structured audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S263_Q131_R1.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
5. Append a concise 1-entry audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
7. Close cleanly (`SOP-17`): `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, exact blockers, report path + SHA-256) + `swarm_wait` in the same final turn.
