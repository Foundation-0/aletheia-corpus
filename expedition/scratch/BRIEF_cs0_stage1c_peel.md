# Auto-SOP27 Recursive Why-Peel & T1-T4 False-Bedrock Sieve: CrystalSpinor-0 Stage-1C

You are `@convergence-weaver` (CPU-only! ZERO GPU usage — Exclusive GPU Slot 1 is currently running `Nanbeige/Nanbeige4.3-3B`!). ZERO Lean builds, ZERO git pushes/PRs.

## Primary Sources (`T^0`) to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE1C_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_V0_STAGE1C_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE1C_VERDICT.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/triton_crystalspinor_kernels.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v1c.py`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1B.md`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kaizen_delta_17/FINDINGS.md` (specifically §1 line-drift note & §2 C2 `SpinorWY` meridian vs phase decomposition!)

## Mandatory Tasks
1. **Auto-SOP27 Recursive Why-Peel + Mandatory T1-T4 False-Bedrock Sieve** across ALL Stage-1C findings & surprises:
   - **Confirmed Breakthroughs (verify exact numbers from `STAGE1C_VERDICT.json`):**
     - Fused Triton `pcs_wy_scan_triton` + `ewald_delta_triton`: `211,248.88 tok/s` (`79.69x` Stage-1B, faster than `L3` RoPE `174K tok/s`), `86/86` GPU fwd/bwd parity `<1e-4` (max `1.83e-6`), `24/24` long-seq parity (max `2.80e-6`), `0` NaN/Inf across all 15 runs & 6,750 updates, `1,269 MiB` peak VRAM, `0 B` teardown, `E0..E5` 6/6 PASS.
     - Zero saturations on BOTH Linear (`0 / 300,959,249,112`) and `Q4.11` Ewald (`0 / 258,201,354,240`)!
     - `4x` OOD length-extrapolation drift: `L1` mean `-0.0012 bpb`, `L2` `-0.0024 bpb`, `L5` `-0.0039 bpb` vs `L3` RoPE `+0.2295 bpb` collapse!
     - Real trained inner-recurrence `Q1.15` `R_stick` across `4.78B` updates: `q115_nearest` `0.2143%` stuck, `q115_truncate` `0.1721%` stuck (`+0.00452 bpb` worse), **`feedback` error-feedback `0.1959%` stuck (`-0.000045 bpb` BETTER than nearest-even!)**.
   - **Peel Every Failing Gate (`G1`, `G2`, `G3`, `G4`, `exit_control`) through T1-T4:**
     - **`G1` (`256`-tok bpb gap vs `4x` drift):** Why does `L1` (`3.48-3.56`) trail `L3` (`3.32-3.42`) at `T=256` by `~0.15 bpb` while beating `L3` by `~0.23 bpb` on `4x` drift? Is this T1 (step budget / LR / embedding capacity), T2 (Ewald/PCS rank / local sliding-window short-range vs long-range), or T4?
     - **`G2` (`L4` `0/9` matched-Lyapunov pairs, `lambda ≈ -1.70` vs `L1` `-0.20..-0.50`):** Test the `kaizen-delta-17` C2 convergence with `SpinorWY` (`math0#338`: `cap_pairwise_contraction_iff` + `leaves_meridian` — meridian `dz/ds` vs phase `dphi/ds` Jacobian split!) via exact-Q (`Fraction`) / CPU diagnostic script (`CUDA_VISIBLE_DEVICES=""`, `3x -I`, `0` bare `assert`s). Prove whether `L4`'s `-1.70` floor is a **T1 calibration bug** OR a **T4 structural obstruction** of two-sided `gamma=0` contraction!
     - **`G3` (`PCS writes 378K/17.9B` & `spheres 8.58M/85.0B` OOR + `per-row pow2 112/86.1B` pole bug):** Peel why `spheres` & `PCS writes` still had OOR while Linear & `Q4.11` hit `0`, verify the post-campaign per-row pole fix (`0` OOR across `50.3M` writes), and state the exact bit-format theorem (`Q4.11` Ewald + fixed-pole per-row `pow2` + unit-sphere `Q1.15` clamp/radius) that yields `0` OOR everywhere.
     - **`G4` & `exit_control` (`T2` single-needle at `1024`: `L1` `12.5/6.25/9.375%` vs `L2` `6.25/3.125/6.25%` vs `L3` `6.25/0/50%`):** Peel why `L1` beat `L2` 3/3 seeds (`+4.17 pp` / `1.8x`) yet missed the high recall threshold, and why `exit_control` failed! Diagnose whether `ewald_delta_triton` key/value normalization or `450`-update byte-level budget is the bottleneck (T1 vs T2 vs T4).
2. **Exact-Q CPU Oracle & Mutant Verification (`CUDA_VISIBLE_DEVICES=""`):**
   - Run an independent exact-`Fraction` / integer CPU verification script (`crystalspinor_v0/verify_sop27_stage1c.py`) checking every new exact bound, `L4` Jacobian floor / meridian-phase theorem, and `Q4.11`/pole-fix invariant across `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) plus mutant kills.
3. **Fix Stage-1B SOP27 Line Drift:**
   - Fix the 2 tiny line-ref citations in `crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1B.md:5,15` (`:34 -> :36` and `:76,121,536 -> :79,121,550`) flagged by `kaizen-delta-17`.
4. **Deliverables:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1C.md` (with explicit T1-T4 verdict per gate, `HALT_CERTIFIED` or exact Stage-2/PR recommendation, exact-Q oracle counts, and PR-readiness assessment for `Moissanite-Labs/kernels` or `Moissanite-Labs/weft`).
   - Update your Mind Crystal (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/convergence-weaver.md`) from `T^0` primaries and verify with `crystal_formula_check.py`.
   - In your final turn, post a concise `<=8L` / `<=1,500 B` `[done]` message (path, SHA-256, T1-T4 verdicts per gate, PR recommendation) + `swarm_wait`.
