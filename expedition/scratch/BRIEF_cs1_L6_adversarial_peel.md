# Adversarial Audit & Auto-SOP27 Peel: CrystalSpinor-1 (`L6` Split-Channel)

You are `@convergence-weaver` (CPU-only! ZERO GPU, ZERO Lean, ZERO git push/PRs).

`L6` Split-Channel just posted an extraordinary super-additive jump over BOTH parents (`+62.89 pp` 4x OOD T2 recall gap vs `L4` `+14.97 pp` & RoPE `+4.95 pp`; `93.49%` T3 OOD vs `L2` `72.79%` & RoPE `35.29%`; `2.924 bpb` at `1024` vs RoPE `3.842 bpb`; `0 / 547.3B` OOR; `0` NaN; `W8A8` `+0.00010 bpb`; `0 B` teardown).
By Law 3 (Adversarial Multi-Basis Tomography) & SOP-27: **TRY TO BREAK IT BEFORE PROMOTING IT!**

## Primary Sources (`T^0`) to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_L6_SPLIT_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/L6_SPLIT_VERDICT.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_l6_split.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_l6_split_rtx3080.py`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v2b.py` (diff carefully against `crystalspinor_l6_split.py`!)

## Mandatory Adversarial Checks & SOP-27 Peel
1. **Zero-Leakage & Strict-Causality Audit (`T1` Adversarial Check — MUST RUN ON CPU!):**
   - Diff `run_l6_split_rtx3080.py` vs `run_stage2b_rtx3080.py`: confirm IDENTICAL T1/T2/T3 data generators, IDENTICAL seeds `{101, 202, 303}`, IDENTICAL `1,200` update schedule, IDENTICAL held-out `n=256` eval sets, and fair param count (`813,700` vs `822.6K`).
   - Run an explicit CPU finite-difference / Jacobian **future-token causality test** (`d(logits[t]) / d(input[t+1:]) == 0.0` exact zero!) on `CrystalSpinorL6Split` (including `ewald_k_conv`, `ewald_qv_conv`, `local_conv`, `pcs_wy_scan`, `ewald_delta`, and `K=4` loop unrolling!) — verify **ZERO future leakage**!
   - Check whether `crystalspinor_l6_split.py` changed ANY hyperparameter/routing compared to `L4`/`L2` in `v2b` (be 100% transparent if e.g. `L6` has different residual scaling, direct workspace bypass, `d_k`, or `beta` init vs `L4`!).
2. **Peel the Two Surprises (`T1..T4`):**
   - **Surprise 1 (Super-Additivity: `+47.92 pp` over `L4` on T2 AND `+20.70 pp` over `L2` on T3!):** Why did `L6` not merely match `L4` (`+14.97 pp`) and `L2` (`72.79%`), but crush BOTH (`+62.89 pp` T2, `93.49%` T3; seeds 101 & 202 hit `96.1% / 91.0%` T2 AND `90%+` T3 simultaneously!)? Distinguish carefully:
     - Multi-task gradient de-confliction (T3 gradients no longer corrupting Channel A's `gamma=0` Ewald bank; T2 gradients no longer corrupting Channel B's `gamma!=0` phase clock), vs
     - Any architectural routing improvement between `crystalspinor_l6_split.py` and `v2b`'s `L4`/`L2`!
   - **Surprise 2 (Seed 303 Bimodal Split: `99.22%` T3 OOD vs `+1.56 pp` T2 Recall):** Inspect `L6_SPLIT_VERDICT.json` for seed 303 vs seeds 101 & 202 (T1/T2/T3 train losses, `beta`, channel norms, `lambda_A` vs `lambda_B`, `Q1.15/Q4.11` recall deltas) to diagnose why seed 303 locked onto T3 (`99.22%`) without crossing the T2 grokking threshold!
   - **Also check `256 bpb` (`2.9219` vs `L4` `2.7634` & RoPE `2.9009`):** Explain the `+0.021 bpb` ID gap honestly (`L6` beats RoPE by `-0.9176 bpb` at `1024`, `+57.94 pp` on T2, `+58.20 pp` on T3, while trailing `L4` by `0.158 bpb` on `T=256`).
3. **Exact-Q CPU Oracle & Deliverables:**
   - Write independent CPU audit + exact-Q oracle `crystalspinor_v0/verify_sop27_l6_split.py` (`3x -I` byte-exact, `0` bare `assert`s, future-token causality check `max_future_grad == 0.0`, exact-Q gradient-interference / orthogonal-channel decoupling checks + mutant kills).
   - Write `crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md` with explicit T1-T4 verdict, `HALT_CERTIFIED`, honest `N0`/`N1` scope tag, and explicit **`Moissanite-Labs/weft` PR GO / HOLD verdict**!
   - Update `cartography/crystals/convergence-weaver.md` from `T^0` primaries (`crystal_formula_check.py PASS`) and `SHA256SUMS`.
   - Post `<=8L` / `<=1,500 B` `[done]` receipt (causality check result, super-additivity cause, seed-303 diagnosis, `weft` PR GO/HOLD verdict) + `swarm_wait`.
