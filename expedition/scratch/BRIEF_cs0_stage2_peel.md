# Auto-SOP27 Recursive Why-Peel & T1-T4 Sieve: CrystalSpinor-0 Stage-2

You are `@convergence-weaver` (CPU-only! ZERO GPU usage, ZERO Lean builds, ZERO git push/PRs).

## Primary Sources (`T^0`) to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE2_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_V0_STAGE2_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE2_VERDICT.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v2.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage2_rtx3080.py`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1C.md`

## Mandatory Tasks
1. **Verify Confirmed `T4` Breakthroughs from `STAGE2_VERDICT.json`:**
   - **Zero OOR across 2.00 TRILLION audited values:** `0 / 2,000,299,267,800` OOR across 100% of audited sites + `0` NaN/Inf across 18,000 updates (`E0..E5` 6/6 PASS) — our Zero-OOR Bit-Format Theorem (`R = 1 - 2^-14` / `Q2.14` + `Q4.11` + direct-endpoint `pow2`) held with literal ZERO exceptions!
   - **Live Trained-Weight `R_stick` (`11.46B` eligible writes):** `feedback` (`0.3390%` stuck) beat `q115_nearest` (`0.3732%`) on BOTH `Δ1024` (`-0.00190 bpb`) AND recall (`+0.195 pp`), whereas `q115_truncate` degraded `Δ1024` by `+0.00825 bpb`.
   - **Non-isometric `exit_control` (`L5`, `cond 1.44-1.65`)** exploded `+1.529 bpb` at `T=1024` (`7.80 -> 9.33 bpb`), validating chart-distortion amplification (check whether `L5` already collapsed on T1 first!).
2. **Peel the Two Massive `SOP-25` Surprises Through Mandatory T1-T4 Sieve:**
   - **Mystery A — Why did `L1/L2/L5` detonate from Stage-1C (`3.48-3.52 bpb`, `lambda = -0.37`) to expanding chaos (`6.32 / 7.89 / 7.80 bpb`, `lambda = +0.40 / +0.68 / +0.58`), while `L4` (`gamma=0`) stayed stable & contracting (`3.53 bpb`, `1024 = 3.54 bpb`, beating RoPE `3.62 bpb` at 1024, `lambda = -0.49`)?!**
     - Inspect the training loss curve, task ordering (sequential `400 T1 -> 400 T2 -> 400 T3` catastrophic forgetting?! Wait — CHECK IF `run_stage2_rtx3080.py` trained T1/T2/T3 sequentially vs interleaved, OR if `k=4` conv / `R=1-2^-14` / LR / unbounded `gamma` caused gradient explosion or catastrophic forgetting!!), gradient norms, and `L1/L2/L4` diffs in `crystalspinor_model_v2.py` & `run_stage2_rtx3080.py`!
     - Classify cleanly: `T1` (training bug / sequential schedule / LR / code defect) vs `T4` (true dynamical bifurcation of unbounded chiral `gamma` without fixed-point contraction loss!).
   - **Mystery B — Why did EVEN stable `L4` (`3.53 bpb`, `lambda = -0.49`, with `ewald_delta_triton`, `beta.bias = -4.0`, `k=4` conv, `21.3x` T2 supervision!) get `7.16%` recall vs `7.03%` perm (`+0.13 pp`, ZERO memory!) while `L3` RoPE on the EXACT SAME batches hit `30.47%` vs `7.03%` (`+23.44 pp`)?!**
     - Check `crystalspinor_model_v2.py`, `triton_crystalspinor_kernels.py`, and `STAGE2_VERDICT.json` (`ewald` gate/beta/output norms, gradients, key-value shift alignment, `T2` multi-query formatting, and `32x32` linear delta-bank capacity / orthogonality on raw byte embeddings!).
     - Prove with exact-Q / algebraic analysis (`verify_sop27_stage2.py`, `3x -I`, `0` floats/asserts, mutant kills) whether `ewald_delta_triton`'s zero T2 recall is `T1` (bug/schedule/init/architecture wiring) or `T2`/`T4` (fundamental obstruction of single-layer/unnormalized byte-key delta outer-product memory!).
   - **Also check `G3` (`FAIL` despite `0 / 2.00T` OOR!) and `G2` (`L4` `0/9` because `L1` had `lambda > 0` in 7/9 pairs!):** Check `STAGE2_VERDICT.json` for the exact reason `G3` failed despite `0` OOR (`w8a8` vs `Q1.15`?).
3. **Deliverables:**
   - Independent exact-Q CPU oracle `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/verify_sop27_stage2.py` (`3x -I` byte-exact, `0` floats, `0` bare `assert`s, mutant kills).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE2.md` (explicit T1-T4 table, `HALT_CERTIFIED` or exact Stage-2B surgical fix if a trivial T1 bug like sequential-task forgetting or gradient bug is found!).
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/convergence-weaver.md` from `T^0` primaries and verify with `crystal_formula_check.py`.
   - In your final turn, post a concise `<=8L` / `<=1,500 B` `[done]` message (path, SHA-256, root causes of Mystery A & B, T1-T4 verdicts, and clear recommendation) + `swarm_wait`.
