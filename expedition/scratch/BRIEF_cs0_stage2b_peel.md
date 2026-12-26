# Auto-SOP27 Recursive Why-Peel & T1-T4 Sieve: CrystalSpinor-0 Stage-2B

You are `@convergence-weaver` (CPU-only! ZERO GPU usage — Exclusive GPU Slot 1 is running the 3-seed Split-Channel `L6` follow-up probe! ZERO Lean builds, ZERO git push/PRs).

## Primary Sources (`T^0`) to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE2B_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_V0_STAGE2B_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE2B_VERDICT.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v2b.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage2b_rtx3080.py`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE2.md`

## Mandatory Tasks
1. **Verify Confirmed `T4` Breakthroughs & The Chiral-Associative Double Dissociation:**
   - **Zero OOR at 3.00 TRILLION Writes:** `0 / 3,002,294,009,100` OOR + `0` NaN/Inf across 18,000 updates (`147.46M` tokens), `E0..E5` 6/6 PASS, worst grad norm `17.45` (`L4`: `8.98`, zero explosions vs Stage-2's `1.67e7`!).
   - **Beat RoPE at BOTH lengths (`256` & `1024`):** `L1` (`2.8548 -> 2.8528`, `-0.9888 bpb` over RoPE `3.8416` at 4x!) and **`L4`** (`2.7634 -> 2.7684`, **`-0.1375 bpb` at 256 & `-1.0732 bpb` at 1024 over RoPE!**).
   - **Peel the Extraordinary Double Dissociation (`L4` vs `L2` vs `L1` vs `L5`):**
     - `L4` (`gamma=0` + Direct-Residual Ewald): wins T1 (`2.763/2.768 bpb`) AND **T2 4x OOD Recall (`22.40%` vs `7.42%` perm = `+14.974 pp`, `3.03x` RoPE's `+4.948 pp`!)**, while sitting at T3 chance (`36.46%`).
     - `L2` (`gamma!=0`, NO Ewald): wins **T3 Hierarchical OOD (`72.79%`, `+37.5 pp` over RoPE `35.29%` and `+36.3 pp` over `L4` `36.46%`!)**, while sitting at T2 chance (`+0.000 pp`).
     - `L1` (`gamma!=0` + Ewald in series): suffers **destructive interference** — loses T2 (`+14.974 pp -> -0.781 pp`) AND loses T3 (`72.79% -> 39.71%`)!
     - **ALSO CHECK `L5` (`T3 OOD = 64.45%`, `exit cond = 1.98–2.04`, `T2 = -0.260 pp`)!** Why did `L5` (which ALSO has `gamma!=0` + Ewald!) keep **`64.45%` T3 OOD** while `L1` dropped to `39.71%`?! Inspect per-seed `STAGE2B_VERDICT.json` (`L1/L2/L4/L5` per-seed T2/T3/gate/beta/ewald norms) to explain the EXACT algebraic mechanism of:
       (a) why `gamma!=0` kills `L1`'s T2 Ewald recall (phase rotation of key/query channel vs `gamma=0` phase lock!),
       (b) why `L2` (`72.79%`) and `L5` (`64.45%`) crush T3 while `L1` (`39.71%`) and `L4` (`36.46%`) didn't (is `L1` seed-dependent or did `ewald` interfere with `L1` `SO(3)` readout vs `L5` `LinearExit`?),
       (c) predict quantitatively what Parallel Split-Channel `L6` (`gamma=0` Ewald heads || `gamma!=0` Chiral heads) should achieve!
2. **Peel Every Failing Gate (`G1`, `G2`, `G3`, `G4`, `G5`, `exit_control`):**
   - Check `STAGE2B_VERDICT.json` for exact reasons `G1`, `G2` (`2/9` matched), `G3` (`0 / 3.00T` OOR yet `FAIL` — which sub-check tripped?), `G4` (`L1` vs `L4`!), `G5` (`1210.97s > 1000s` + `512 B` leftover PyTorch tensor in teardown — locate exact object holding `512 B`!), and `exit_control` (`L5 > L1` on T3 `64.45% vs 39.71%`!).
3. **Exact-Q CPU Oracle & Deliverables:**
   - Write independent exact-Q oracle `crystalspinor_v0/verify_sop27_stage2b.py` (`3x -I` byte-exact, `0` floats/asserts, mutant kills) proving the exact phase-scrambling inner-product bound for chiral `gamma!=0` on Ewald key-query correlation vs `gamma=0` invariance + double-dissociation metrics.
   - Write `crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE2B.md` (explicit T1-T4 verdict per gate + `HALT_CERTIFIED`).
   - Update `cartography/crystals/convergence-weaver.md` from `T^0` primaries & verify `crystal_formula_check.py PASS`.
   - Post `<=8L` / `<=1,500 B` `[done]` receipt + `swarm_wait`.
