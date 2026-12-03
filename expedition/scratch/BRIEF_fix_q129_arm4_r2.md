# Brief: `@fix-q129-arm4-r2` — Close R2 `P1-01` (1) & `P2-01..07` (7) in `Track S261 / EXP-Q129 Arm 4` (`GLGaugeTheory`)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 11, 20).

## Target & R2 Audit Report
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/`
- Blinded R2 Report (`NEEDS-FIX`, `P0=0 | P1=1 | P2=7`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM4_R2.md` (`sha256:26934a90c2dadb7cb46c6186280d98ef6ede9f29e337981ee42258f4fc47e883`).
- **SEALED ANCHORS:** NEVER touch `../PREREG_Q129.md` (`6bde60c6`) or `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`)!

## Required Surgical Fixes (Read `AUDIT_S261_Q129_ARM4_R2.md` in `<=120L` slices and close ALL 8 items!)
1. **`R2-P1-01` (Blocking — `verify_gl_gauge.py:110-139,905,1017,1165`):** Close the command-prefix (`open ... in`, `partial`, `scoped`, `local`, `mutual`, `where`, `noncomputable`, `private`, `protected`, `unsafe`, etc.) declaration-extractor bypass cleanly AND ban/reject depth-0 `open ... in` / `partial` / `mutual` / `unsafe` / `scoped` / `local` modifiers (and verify via live Lean full-env `collectAxioms` / exact declaration set parity!). Add dedicated R5 negative test(s) proving the verifier catches a `partial`/`scoped`/`local`/`open ... in` bypassed declaration!
2. **All `7` `P2` Items (`R2-P2-01`..`R2-P2-07`):**
   - `R2-P2-01`: Fix `dirfd` leak (close in `try/finally`!).
   - `R2-P2-02`: Add `sys.modules` to AST ban list (+ R5 test).
   - `R2-P2-03`: Fix `#check` comment handling in Lean scanner.
   - `R2-P2-04`: Fix `lam=0` docstring wording.
   - `R2-P2-05`: Harden `_remove_tmp_tree` against symlinks (never follow symlinks during cleanup).
   - `R2-P2-06`: Tighten `lakefile.toml` `license` / key-value strict validation.
   - `R2-P2-07`: Enforce strict `pass is True` (never truthy int `1`) in JSON gate verification.

## Hard Verification Gates (CPU-ONLY — ZERO GPU, ZERO `.lake`/`__pycache__`/ELF leftovers!)
1. Confirm `../PREREG_Q129.md` (`6bde60c6`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`) UNCHANGED.
2. Live `/tmp` Lean 4.36.0 `lake build` RC=0 + `VerifyAxioms.lean` RC=0 (`315/315` `<= [propext, Quot.sound]`, `0` forbidden, `packages=[]`).
3. `3x` `python3 -I -B verify_gl_gauge.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> bit-identical PASS + isolated `/tmp` standalone PASS (`--standalone --check --test` RC=0, `--require-expedition-anchors` RC=2, `--static-lean --check` RC=1).
4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory --scripts verify_gl_gauge.py --lean-audit --allow-project-import GLGaugeTheory --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
5. Clean `/tmp` dirs; update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and append `AUDIT_LOG.md`.
6. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with all 8 fixes closed, `3x -I` hash, standalone PASS, `audit-check PASS`, SHAs) + `swarm_wait` in the same final turn.
