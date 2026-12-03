# Brief: `@fix-q129-arm4` — Remediate All `P1` (2) & `P2` (13) Findings in `Track S261 / EXP-Q129 Arm 4` (`GLGaugeTheory`)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 11, 20).

## Target & Audit Report
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/`
- Blinded R1 Audit Report (`P0=0 | P1=2 | P2=13`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM4_R1.md` (`sha256:3ce1c31b5c9293ac110a5c49ad4576726ca04a771cb0ce68c055ff46fd016dce`).
- **CRITICAL SEALED-ANCHOR GUARD:** NEVER touch parent `../PREREG_Q129.md` (`6bde60c6...`), `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`), or `arm1..3d`! (For `P2-13`, add any Arm-4 preregistration addendum INSIDE `arm4_gl_gauge_theory/` or `AUDIT_LOG.md`, NOT by editing sealed `../PREREG_Q129.md`!)

## Required Remediations (Read `AUDIT_S261_Q129_ARM4_R1.md` in `<=120L` slices and close ALL 15 findings!)
1. **`P1-01` (Blocking — `verify_gl_gauge.py:1925`):** `--check` MUST return nonzero exit code (`1`) whenever `overall_pass` is `False` (never return `0` on failed verdict!). Add a dedicated R5 negative test confirming `--check` exits nonzero when `overall_pass=False`.
2. **`P1-02` (Blocking — `verify_gl_gauge.py:1462-1482`):** Make `verify_prereg_anchors` support **standalone/public execution** cleanly! When parent `../PREREG_Q129.md` & `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` are present (in-expedition mode), verify their exact SHA-256 hashes fail-closed; when running standalone (e.g., via `--standalone` flag or in a standalone public copy where parent files do not exist, AND explicitly recorded in `STAGE1_VERDICT.json` under `anchor_mode: "expedition" | "standalone"` — never silently skipped if `--require-expedition-anchors` is set!), succeed cleanly while keeping the default in-expedition check fail-closed! Test BOTH modes in `--test`!
3. **All `13` `P2` Findings (`P2-01`..`P2-13`):**
   - `P2-01..06, P2-11`: Close all verifier hardening items (`fstat` check, literal `0` handling, vacuity checks, declaration/namespace scanning, `s!"{...}"` interpolation `{}` parsing, `ast.Div` ban, strict UTF-8 handling, plus any R5 tests).
   - `P2-07..10`: Tighten ALL prose/doc labels in `STAGE1_REPORT.md` & Lean docstrings (`1-NN` vs `mKNN`, `rank<=1`, singular `circ4`, `eigenbasis`/`normSq` exact wording — zero overclaim!).
   - `P2-12`: Ensure clean standalone packaging hygiene (`LICENSE` MIT, `README.md`, clean Lake `license` field if needed, zero internal IDs in standalone public files while keeping `STAGE1_VERDICT.json` / `STAGE1_REPORT.md` honest and clean).
   - `P2-13`: Add clean Arm-4 preregistration addendum file inside `arm4_gl_gauge_theory/` (NEVER mutate sealed `../PREREG_Q129.md`!) and cross-reference in `AUDIT_LOG.md`.

## Hard Verification Gates (CPU-ONLY — ZERO GPU, ZERO `.lake`/`__pycache__`/ELF leftovers!)
1. Confirm `../PREREG_Q129.md` (`6bde60c6...`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`) SHA-256s are UNCHANGED.
2. Build & verify Lean 4.36.0 in a private `/tmp` copy (`packages=[]`, `0` Mathlib, `lake build` RC=0, `VerifyAxioms.lean` RC=0 covering 100% of public decls, `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler`).
3. Run `3x` `python3 -I -B verify_gl_gauge.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> bit-identical PASS, ALL scientific + negative R5 controls PASS (including new R5 for `P1-01`, `P1-02`, and `P2-01..06,11`), AND test standalone execution in a `/tmp` isolated copy (no parent `PREREG_Q129.md`) -> PASS!
4. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory --scripts verify_gl_gauge.py --lean-audit --allow-project-import GLGaugeTheory --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
5. Delete all `/tmp` dirs; verify 0 `.lake`/`__pycache__`/ELF inside `expedition/`.
6. Update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and append a concise remediation receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
7. Close cleanly (`SOP-17`): `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with decl count, all `P1-01..02` + `P2-01..13` closed, `3x -I` hash, standalone test PASS, `audit-check PASS`, key SHAs) + `swarm_wait` in the same final turn.
