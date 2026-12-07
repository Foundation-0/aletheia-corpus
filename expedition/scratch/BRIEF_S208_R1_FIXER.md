# Track S208 R1 Surgical Closure (`s208-r1-fixer-cpu`) — CPU-Only

## Mission (STRICTLY CPU-ONLY — ZERO GPU / ZERO CUDA / ZERO PyTorch / ZERO Claude!)
Close the SINGLE HIGH (`S208-H1`) + `8` MEDIUMs (`S208-M1..M8`) from `$HOME/Projects/expedition/verification/reports/AUDIT-S208-CMHC-KASHI-CRT-R1.md` (`7ff7efcb...`) inside `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/` (do NOT touch `AUDIT_LOG.md` or external repos).

## Exact Closures (Read `AUDIT-S208-CMHC-KASHI-CRT-R1.md` in Bounded `<=120L` Slices)
1. **`S208-H1`:** Bind ALL `PREREG_S208.json` gate keys verbatim (`pure_q_ast_and_r5_and_audit_pass` matching PREREG exactly, never renamed/unbound!), record explicit `lean_verification_mode` (`static_log_verified` vs `live_lean_verified`) in `STAGE1_VERDICT.json`, and ensure `STAGE1_REPORT.md` only claims live `lake build + leanchecker RC=0` when actually run in `--live-lean` mode (or accurately states the mode from `STAGE1_VERDICT.json`)!
2. **`S208-M1..M8`:**
   - `M1`: Add explicit `+` and `*` ring homomorphism proofs to `os2_crt4` / `os2_alt` in `ContractiveBirkhoffAndCRT.lean` (`0` axioms!).
   - `M2`: Explicitly link `kashi_cmhc_km` to the `cmHC` contraction hypothesis in Lean.
   - `M3`: Strengthen `os2_freivalds` theorem beyond `Int` sum-only (or honestly scope its statement in Lean + report!).
   - `M4`: Fix BF16 `_gpd` tolerance/threshold so clean BF16 GEMMs have `0%` false-positive rate (fixing the `15/16` clean FP artifact!).
   - `M5`: Fix the Law-5 `tau >= 0` framing accurately per R1 audit finding.
   - `M6`: Ensure R5 `eta`/`kashi` negative controls fail on their actual mathematical check (not prematurely on PREREG hash).
   - `M7`: Make RRNS signed vs unsigned range handling completely exact and consistent.
   - `M8`: Close AST / Lean-comment / `bool == int` / strict JSON duplicate-key gaps in `verify_s208_exact.py`.
3. Re-compile live Lean `4.36.0` (`lake build` + `leanchecker --fresh RC=0` + `VerifyAxioms.lean` proving `0` axioms across ALL theorems; remove `.lake/` cleanly after `--check --live-lean RC=0`), run `aletheia mutate --max-mutants 0` (`100%` target), `3x -I` bit-identical `--check` (`rederived == STAGE1_VERDICT.json` & `report == rendered`), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s208-cmhc-kashi-crt" --lean-audit --scripts --safety-scan --include-host-hygiene` PASS!

## Handoff
Keep context `< 240K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`1/1 H + 8/8 M` closed, live Lean theorem count + `0` axioms, BF16 `0%` clean FP + CRT catch rates, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!
