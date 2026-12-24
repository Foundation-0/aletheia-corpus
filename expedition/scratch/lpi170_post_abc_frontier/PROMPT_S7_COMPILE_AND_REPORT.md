# LPI-170 Strike S7 Finalize (<= 180s): Finish Compiling SignedDefectDazeBridge.lean & Write Reports

`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SignedDefectDazeBridge.lean` (17 KB) is ALREADY written, and all 4 dependency `.olean`s are ALREADY compiled in `/tmp/lpi170_s7_olean` with env in `/tmp/lpi170_s7_env.sh`!

## Strict 3-Step Execution (<= 180s total)
1. Source `/tmp/lpi170_s7_env.sh`, compile `SignedDefectDazeBridge.lean` to `/tmp/lpi170_s7_olean/SignedDefectDazeBridge.olean` with Lean `v4.36.0`, fix any remaining tactic/type errors cleanly (0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`), run `leanchecker -v SignedDefectDazeBridge`, and capture `#print axioms` on every public theorem (`⊆ [propext, Classical.choice, Quot.sound]`).
2. Immediately write BOTH:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S7_IMPORTED_BRIDGE_REPORT.md` (verbatim imported theorem signatures bridging `SignedDefectCalculus` ↔ `DazeConservedCurrent`/`DazeContinuumSeam` and Rouché boundary dominance ↔ `DazeCounting`, `leanchecker -v` & `#print axioms` output, honest Law-4 `N0/N1/N2` verdict on closing W2 and W5).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S7_SUMMARY.md` (`<=25` lines).
3. Clean up `/tmp/lpi170_s7_olean` and `/tmp/lpi170_s7_env.sh` AFTER `leanchecker -v` passes and reports are written. Do NOT modify git repos or push to GitHub.
