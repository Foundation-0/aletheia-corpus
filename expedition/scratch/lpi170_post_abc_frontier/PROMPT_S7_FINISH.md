# LPI-170 Strike S7 Finish (<= 240s): Write & Verify Imported SignedDefectDazeBridge.lean

All 4 dependency `.olean` files are ALREADY compiled in `/tmp/lpi170_s7_olean` (`DazeConservedCurrent.olean`, `DazeContinuumSeam.olean`, `DazeCounting.olean`, `SignedDefectCalculus.olean`) and the exact Lean `v4.36.0` environment is saved in `/tmp/lpi170_s7_env.sh`!

## Strict Execution Plan (<= 240s)
1. Source `/tmp/lpi170_s7_env.sh` (verify `LEAN_PATH` includes `/tmp/lpi170_s7_olean`) and inspect ONLY the exported theorem/def signatures of `SignedDefectCalculus.lean`, `DazeConservedCurrent.lean`, `DazeContinuumSeam.lean`, and `DazeCounting.lean` (<= 30s).
2. Immediately write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SignedDefectDazeBridge.lean` that **GENUINELY `import`s**:
   - `SignedDefectCalculus`
   - `DazeConservedCurrent`
   - `DazeContinuumSeam`
   - `DazeCounting`
   and proves **non-vacuous, nontrivial imported theorems**:
   - **Part A (Close W2):** Explicit functorial bridge transporting conserved-current / signed-defect rigidity between `SignedDefectCalculus` (`cat0_conserved_flat`, `defect_balanced_by_opposing_flux`, `FullNorm`) and the actual imported structures of `DazeConservedCurrent` / `DazeContinuumSeam` (proving the exact `ℝ`/`Finset` or integer-valued lifting connecting both imports cleanly — zero handwaving!).
   - **Part B (Close W5):** Exact Rouché Boundary Dominance ↔ `DazeCounting` Monotone-Phase Winding bridge importing `DazeCounting` — proving that a strict boundary-dominance / linearized Taylor-remainder margin (`|f(z0)| + M2*r^2/2 < |f'(z0)|*r` or homotopy `|g| < |f|`) preserves sign/winding count and pins uniqueness compatibly with `DazeCounting`'s `velocity_negative` / `count_squeeze`!
3. Compile `SignedDefectDazeBridge.lean` with Lean `v4.36.0`, run `leanchecker -v` exit 0, and capture `#print axioms` (must be `⊆ [propext, Classical.choice, Quot.sound]`, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`).
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S7_IMPORTED_BRIDGE_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S7_SUMMARY.md` (`<=25` lines)
5. Clean up `/tmp/lpi170_s7_olean` and `/tmp/lpi170_s7_env.sh` BEFORE exiting. Do NOT modify git repos or push to GitHub.
