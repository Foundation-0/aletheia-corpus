# Tidepool v2.4 Report & SOP-25 x SOP-27 Peel Writer (Fast Final Pass — NO Re-Benchmarking Needed!)

## Context (ALL Experimental Data Already Captured!)
Do NOT re-run any 30s training sweeps or recompile `tidepool`! Every single required number is ALREADY captured on disk:
1. Full 30s/arm `v2.4` pilot JSONs in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v24_pilot/` (self-test `171/171` PASS, `V4-1` AVX-512 pressure solver `194.02 us -> 71.18 us` [`2.73x`], `G1` `33,683` vs `26,398 sites/s` [`1.276x` FASTER than AR!], `Eq. 10 R_ret = 0.381105` [`61.89%` CE gradient annihilated by fixed `GF(16)` readout], host `loadavg 1.50`, `MemAvailable 17.2 GiB`).
2. The decisive 384-update 2x2 factorial ablation ALREADY isolated the exact root cause of the `v2.3 -> v2.4` BPB regression (`4.7778 -> 5.0590`)! Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/v24_ablation_extracted.txt`:
   - `C0 (v23-ref, V4-3 OFF, V4-5 OFF): val_bpb_det = 4.861315, gate = 0.508`
   - `C1 (v24-full, V4-3 ON, V4-5 ON): val_bpb_det = 5.081438, gate = 0.368` (`+0.220` regression!)
   - `C2 (V4-5 OFF, V4-3 ON): val_bpb_det = 5.108085, gate = 0.362` (still regressed!)
   - `C3 (V4-3 OFF, V4-5 ON): val_bpb_det = 4.840311, gate = 0.503, wall = 11.37s` (**RECOVERED AND BEAT `C0` BY `-0.021 BPB` AND FASTER!**)
   - `C4 (V4-3 OFF, V4-5 OFF): val_bpb_det = 4.861315, gate = 0.507671` (bit-identical to `C0`!)
   - **EXACT ROOT CAUSE PROVED:** `V4-3` (restored revealed-prefix lanes) caused the entire regression; `V4-1`, `V4-2`, and `V4-5` ALL WIN!

## Your Fast, Bounded Tasks (Finish in <3 Minutes!)
1. Read ALL summary JSON files in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v24_pilot/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/v24_ablation_extracted.txt` to pull exact numbers for `G1..G6` (including `V4-2` SIMD cert overhead `C` ms and `G5` ratio, `G3`, `G4` W4 parity/KL, `G6` ablation, `Eq. 10 R_ret`).
2. Inspect the exact ~20 lines of `V4-3` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/model.hpp` (or `experiment.hpp`) to state in ONE clean equation/mechanism WHY `V4-3` degraded `gate` from `0.508` to `0.368` and increased BPB by `+0.220` (e.g., masked-vs-unmasked distribution mismatch or prefix-lane leakage/scaling), and remove any stray debug files (`dbg_v24*`) in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` or `stage3b_v24_pilot/`.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W24_LPI239_TIDEPOOL_V24_PILOT.md` (**ZERO em dashes `\u2014`!**) containing:
   - Complete `v2.3` vs `v2.4` `G1..G6` Gate Table + `V4-1` (`2.73x`), `V4-2` (`C` ms), `Eq. 10 R_ret = 0.381105`, and 2x2 factorial ablation table (`C0..C4`).
   - Full `SOP-25 x SOP-27` Why-Peel (T1-T4 bedrock sieve) of BOTH (a) why `V4-3` regressed (`gate 0.508 -> 0.368`) while `V4-5` helped (`-0.021 BPB`), and (b) why fixed `GF(16)` readout loses `61.89%` of cross-entropy gradient (`R_ret = 0.3811`).
   - Exact **`Tidepool v2.5` Architectural Unlock Specification** (`V4-1` + `V4-2` + `V4-5`, drop `V4-3`, PLUS **`arXiv:2611.10556v2` `onóna` post-softmax twin-table rank escape** + **`arXiv:2601.07372v2` `Engram` hashed n-gram memory** + **`chorus-grad` Sigsoftmax** with concrete C++20 data structures and falsifiable `G1..G6` kill gates).
   - Non-hedged verdict: `GO_SPEED_CERT_G2_STRUCTURAL_PIVOT`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V24_PILOT.md` (concise standalone `SOP-25 x SOP-27` T1-T4 false-bedrock sieve record for the `V4-3` BPB regression + `R_ret = 0.3811` wall, **ZERO em dashes!**) AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V24_PILOT.md` (`<=20L`, **ZERO em dashes `\u2014`!**, exact `G1..G6` numbers, `R_ret`, `C0..C4` root cause, verdict, report SHA-256).
5. Verify `em_dash_count == 0` on all three files before exiting!
