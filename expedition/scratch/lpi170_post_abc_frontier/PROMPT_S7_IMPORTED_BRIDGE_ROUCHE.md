# LPI-170 Strike S7: Imported SignedDefect ↔ DAZE Bridge & Rouché–Winding Lean Theorem

In Strike S2, `SignedDefectCalculus.lean` proved 37 core-Lean theorems, and SOP-27 tagged two `FALSE_BEDROCK_SUSPECT` gaps:
- **W2 gap:** `SignedDefectCalculus.lean` did not actually `import` `DazeConservedCurrent` / `DazeContinuumSeam` / `DazeCounting` (bridge was statement-shape only).
- **W5 gap:** The exact operator seam between Rouché boundary dominance (`C_21c`) and `DazeCounting.lean`'s monotone-phase winding was not yet formalized in Lean 4.

## Strict Execution Plan (Total <= 320s, WRITE CODE BY TURN 3!)
Use pinned Lean `v4.36.0` (`LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`).
1. **Quick read (<= 45s):** Inspect ONLY the module headers & key theorem/def signatures of:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SignedDefectCalculus.lean`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeConservedCurrent.lean`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeContinuumSeam.lean`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeCounting.lean`
   (Check which ones are core-Lean vs Mathlib; compile their `.olean`s into `/tmp/lpi170_s7_olean` so your new file genuinely `import`s them!)
2. **Write & verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SignedDefectDazeBridge.lean`:**
   - **GENUINELY `import`** `SignedDefectCalculus` AND at least `DazeConservedCurrent`, `DazeContinuumSeam`, `DazeCounting` (using `LEAN_PATH="/tmp/lpi170_s7_olean:..."` with Mathlib from `portal_lsernau_abc_lean/repo` if any DAZE file imports Mathlib!).
   - **Bridge Part A (Close W2):** Define the explicit functorial map / specialization connecting DAZE's actual declared conserved-current / Schur / continuum-seam structures to `SignedDefectCalculus` (and prove >= 3 imported theorems transporting rigidity/balance across the actual imported definitions — NO vacuous re-statements!). If a true type/representation obstruction exists between `List ℤ` and `ℝ`/`Finset`, prove the exact `ℝ`/`Finset` lifted version AND connect it explicitly to both imports!
   - **Bridge Part B (Close W5):** Formalize the **Rouché Boundary Dominance ↔ Monotone-Phase Winding Degree Bridge** importing `DazeCounting`: prove that a strict Rouché dominance margin (`|g| < |f|` or linearized Taylor remainder `|f(z0)| + M2*r^2/2 < |f'(z0)|*r`) preserves the winding/sign-crossing count and matches `DazeCounting`'s monotone-velocity zero-pinning uniqueness!
   - **Verify:** `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, `leanchecker -v` exit 0 on `SignedDefectDazeBridge`, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`.
3. **Write deliverables:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S7_IMPORTED_BRIDGE_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S7_SUMMARY.md` (`<=25` lines)
4. Clean up `/tmp/lpi170_s7_olean` before exiting. Do NOT modify git repos or push to GitHub.
