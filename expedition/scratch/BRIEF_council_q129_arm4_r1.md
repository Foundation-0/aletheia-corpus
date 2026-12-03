# Brief: `@council-q129-arm4-r1` — Blinded External R1 Audit of `Track S261 / EXP-Q129 Arm 4` (`GLGaugeTheory`)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Scope
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/`
- Scope: `315` Pure-`Init` Lean 4.36.0 declarations (`FieldQ`, `BilinearGLGaugeObstruction`, `HankelRankLowerBound`, `KroneckerWalshSpectral`), `VerifyAxioms.lean`, `lakefile.toml`, `verify_gl_gauge.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, R5 controls (`4` scientific + `17` negative/tamper).
- **SEALED ANCHORS CHECK:** Verify `PREREG_Q129.md` (`6bde60c6...`) and `PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`) in parent track dir remain untouched.

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`qwen`** (`qwen4-max` ONLY via `qwen` CLI — `--max-session-turns 42 --max-wall-time 900s`, explicit instruction in blinded prompt to read files in `<=450`-line slices!).
- Fallback (if `qwen` fails/rate-limits): **`opencode`** (`opencode-go/glm-5.3`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the mathematical/verification audit criteria and the read-only snapshot path `$HOME/.cache/aletheia-snaps/q129_arm4_r1_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/q129_arm4_r1_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/verify_gl_gauge.py --check --test` (verify bit-identical output + `STAGE1_VERDICT.json` parity + `4/4` scientific & `17/17` negative R5 controls + live `/tmp` Lean 4.36.0 `VerifyAxioms` `315/315` `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory --scripts verify_gl_gauge.py --lean-audit --allow-project-import GLGaugeTheory --strict-ancestors --safety-scan --include-host-hygiene`
3. Instruct the blinded external auditor (reading in `<=450L` slices) to check deeply for:
   - Vacuity, tautology, degenerate hypotheses, or over-strong prose claims in `BilinearGLGaugeObstruction` (`GL(d)` dual readout invariance, Gram PSD vs indefinite, balance->`O(d)`, unscaled & scaled SVD Procrustes lower bound `2||sR-A||_F^2 >= (s_p-s_q)^2` vs whitened 0-error, `mKNN`-vs-`M*` witness), `HankelRankLowerBound` (`0`-choice rank-nullity, Krylov `m<=d`, Vandermonde/exp vs rank-1, mod-`P` & `4+8=12`), and `KroneckerWalshSpectral` (Walsh ortho/inv/Parseval, Thm 5 PMI eigenbasis, `Fourier_4 x Walsh_d`).
   - Any verifier/AST/Lean-lexer/strict-JSON/`O_NOFOLLOW`/`lakefile.toml`/`VerifyAxioms.lean` bypasses or mismatches between `STAGE1_REPORT.md` and actual Lean theorem signatures.
   - Readiness for public `Moissanite-Labs/transverse-interp` + `Foundation-0/ground0` Wave C registration (`P0/P1/P2` classification).
4. Save full structured audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM4_R1.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
5. Append a concise 1-entry audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
7. Close cleanly (`SOP-17`): `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, exact blockers, report path + SHA-256) + `swarm_wait` in the same final turn.
