# Brief: `@fix-s265` — Close R1 `P1-1` (1) & `P2-1..6` (6) in `Track S265` (`ISPPureInit`, `522` Pure-`Init` Decls!)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 11, 20).

## Target & R1 Audit Report
- Target directory: `$HOME/Projects/expedition/track-s265-isp-pure-init/`
- Blinded R1 Report (`muse / muse-wonder-full-1.0`, `NEEDS-FIX`: `P0=0 | P1=1 | P2=6`): `$HOME/Projects/expedition/verification/reports/AUDIT_S265_ISP_PURE_INIT_R1.md` (`sha256:3e985a416e44be8cd64cd09ba982ce43b57659992a54f1a6bc1e2246ec8971d4`).

## Required Surgical Fixes (Read `AUDIT_S265_ISP_PURE_INIT_R1.md` in `<=120L` slices and close ALL 7 findings!)
1. **`P1-1` (Blocking — `verify_isp_pure_init.py:864,936`):** Ban `protected` and `noncomputable` modifiers (per `AGENTS.md` Rule 11!), explicitly account for/verify `private` declarations (either promote them cleanly or track `private` decls via full-env `collectAxioms` + strict scanner parity so ZERO `protected`/`private`/`noncomputable` declarations can ever bypass static OR live verification!), and add a dedicated R5 negative test confirming `protected theorem cheat : True := trivial` AND `private theorem cheat : True := trivial` are BOTH rejected!
2. **All `6` `P2` Nits (`P2-1`..`P2-6`):**
   - Char/brace lexer edges (`:685,770`) + R5 test.
   - Add the `5` missing milestone pins (`:212`, bringing live kernel-pinned milestone types to `31/31`!).
   - Close AST edge cases / dead `getattr` (`:1911,2000`).
   - Clean dead `v_m`/helpers (`:1506,400`).
   - Fix `J_3` header comment (`CyclicKrylovObstruction.lean:18`).
   - Fix `map1` fold (`:1286`).

## Hard Verification Gates (CPU-ONLY — ZERO GPU, ZERO `.lake`/`__pycache__`/ELF leftovers!)
1. Live `/tmp` Lean 4.36.0 `lake build` RC=0 (0 warnings, `packages=[]`), `VerifyAxioms.lean` RC=0 (100% of public decls `<= [propext, Quot.sound]`, `0` forbidden), full-env `collectAxioms` `0` forbidden/unaudited, ALL live kernel-pinned milestone types PASS.
2. `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --test` bit-identical PASS + isolated `/tmp` standalone copy run (`--standalone --generate --check --test` RC=0, `0` internal IDs, `--require-expedition-anchors` RC=2, `--static-lean --check` RC=1, `audit-check` PASS).
3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s265-isp-pure-init --scripts verify_isp_pure_init.py --lean-audit --allow-project-import ISPPureInit --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
4. Clean `/tmp` dirs; update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `README.md`, append `AUDIT_LOG.md`.
5. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with exact decl count, all `7/7` R1 findings closed, `3x -I` hash, standalone PASS, `audit-check PASS`, SHAs) + `swarm_wait` in the same final turn.
