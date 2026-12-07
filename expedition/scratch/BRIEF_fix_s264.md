# Brief: `@fix-s264` — Close R1 `P1-1` (1) & `P2-1..6` (6) in `Track S264` (`NimbusSheaf`, `432 -> 435` Pure-`Init` Decls!)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 11, 20).

## Target & R1 Audit Report
- Target directory: `$HOME/Projects/expedition/track-s264-nimbus-sheaf-lean/`
- Blinded R1 Report (`NEEDS-FIX`, `P0=0 | P1=1 | P2=6`): `$HOME/Projects/expedition/verification/reports/AUDIT_S264_NIMBUS_SHEAF_R1.md` (`sha256:741be5336baa0a940516618d690582dc7453e3cbc5f9701db9d80a6716a6275a`).

## Required Surgical Fixes (Read `AUDIT_S264_NIMBUS_SHEAF_R1.md` in `<=120L` slices and close ALL 7 findings!)
1. **`P1-1` (Blocking — `verify_nimbus_sheaf.py:855,860,1081-1082`):** Upgrade declaration/identifier regexes to support Unicode Lean identifier characters (`lift₂`, `indOn₂`, `indOn₃`), include all 3 in `VerifyAxioms.lean` (`435/435` public decls / `300` theorems!), and add an R5 negative/positive test confirming Unicode identifiers are captured and verified!
2. **All `6` `P2` Findings (`P2-1`..`P2-6`):**
   - `P2-1`: Fix `_open_dir_chain` (`:411-434`) fd leak guard (`try/except` close intermediate dirfds).
   - `P2-2`: Align `--static-lean --test` exit behavior with spec (`:2646` vs L22).
   - `P2-3`: Add `getattr`/`setattr`/`delattr` to AST ban list (`:1645-1661` + R5 test).
   - `P2-4`: Add clear `eps=0` boundary note for `power_tower_on_line_stable`.
   - `P2-5`: Remove inert expedition anchor literals (`:51-53,2010,2550`) cleanly so standalone verifier has zero expedition strings.
   - `P2-6`: Clean draft comment at `StepanovWeilToy.lean:729`.

## Hard Verification Gates (CPU-ONLY — ZERO GPU, ZERO `.lake`/`__pycache__`/ELF leftovers!)
1. Live `/tmp` Lean 4.36.0 `lake build` RC=0 (0 warnings, `packages=[]`), `VerifyAxioms.lean` RC=0 (**`435/435`** `<= [propext, Quot.sound]`, `0` forbidden), full-env `collectAxioms` `742/742` (`0` forbidden/unaudited), `18/18` live kernel pins.
2. `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --test` bit-identical PASS + isolated `/tmp` standalone copy run (`--standalone --generate/--check --test` RC=0, `0` internal IDs, `--require-expedition-anchors` RC=2, `--static-lean --check` RC=1, `audit-check` PASS).
3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s264-nimbus-sheaf-lean --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
4. Clean `/tmp` dirs; update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `README.md`, append `AUDIT_LOG.md`.
5. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with `435/435` decls, all `7/7` R1 findings closed, `3x -I` hash, standalone PASS, `audit-check PASS`, SHAs) + `swarm_wait` in the same final turn.
