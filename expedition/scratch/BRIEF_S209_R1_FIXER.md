# Track S209 R1 Surgical Closure (`s209-r1-fixer-cpu`) — CPU-Only

## Mission (STRICTLY CPU-ONLY — ZERO GPU / ZERO CUDA / ZERO PyTorch / ZERO Claude!)
Close the SINGLE HIGH (`S209-H1`) + `6` MEDIUMs (`S209-M1..M6`) from `$HOME/Projects/expedition/verification/reports/AUDIT-S209-CONJECTURES-HERITAGE-R1.md` (`808a6112...`) inside `$HOME/Projects/expedition/track-s209-formal-conjectures-ismi/` (do NOT touch `AUDIT_LOG.md` or external repos).

## Exact Closures (Read `AUDIT-S209-CONJECTURES-HERITAGE-R1.md` in Bounded `<=120L` Slices)
1. **`S209-H1`:**
   - Ensure `pure_q_ast_and_r5_and_audit_pass` checks ALL bound AST + R5 + audit/axiom conditions cleanly (never just `r5==20 & float==0`!).
   - Record explicit `lean_verification_mode` (`static_log_verified` vs `live_lean_verified`) in `STAGE1_VERDICT.json` and render `STAGE1_REPORT.md` conditionally so static `--check` never claims live `lake build + leanchecker` ran when it did not!
   - Make `--check --live-lean` work cleanly even when `.lake/` is absent (run `lake build` inside a clean temp workdir or build + clean `.lake/` properly!).
2. **`S209-M1..M6`:**
   - `M1`: Strengthen the 4 Lean proxy theorems + `oqp23` `3/12` off-diagonals in `ConjecturesAndHeritage.lean` (or prove full exact off-diagonal bounds cleanly with `0` axioms!).
   - `M2`: Fix `strip_lean_comments` nested comment / string-literal handling so `sorry` can never be swallowed.
   - `M3`: Handle `lakefile`/`[]` parsing safely without crashes.
   - `M4`: Close AST bypass checks (`pow`, `importlib`, `globals`, `builtins`, `__truediv__`, aliased `Fraction`).
   - `M5`: Ensure R5 negative controls test their exact mathematical invariant (not dying on early guard).
   - `M6`: Enforce `type(a) is type(b)` (never `bool == int`) + `object_pairs_hook` dup-key reject + `allow_nan=False`.
3. Re-compile live Lean `4.36.0` (`lake build` + `leanchecker --fresh RC=0` + `VerifyAxioms.lean` proving `0` axioms across ALL theorems; remove `.lake/` cleanly after `--check --live-lean RC=0`), run `aletheia mutate --max-mutants 0` (`100%` target), `3x -I` bit-identical `--check` (`rederived == STAGE1_VERDICT.json` & `report == rendered`), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s209-formal-conjectures-ismi" --lean-audit --allow-project-import ConjecturesAndHeritage --scripts --safety-scan --include-host-hygiene` (NEVER `-I`!) PASS!

## Handoff
Keep context `< 240K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`1/1 H + 6/6 M` closed, live Lean theorem count + `0` axioms, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!
