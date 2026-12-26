# Tidepool v2.5 Continuation: Compile, Self-Test, 30s/arm Pilot & Report (Starting from Already-Written `v25.hpp` + `src/*.hpp`)

## Context
The prior workers ALREADY implemented `Tidepool v2.5` (`V5-1` disable `V4-3` + decouple `V4-5` slot 22, `V5-2` `onona` `TwinHead`, `V5-3` `Engram` hashed n-gram memory, `V5-4` `chorus-grad` Sigsoftmax) across `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/{v25,model,config,optimizer,diagnostics_v21,checks,ablation,experiment,self_test_v2}.hpp` AND compiled `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` cleanly (`1,746,392 B`, Dec 21 10:52). Check the tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/tidepool_v25_run_report_mistral.log` first to see which step (`self_test` / pilot / ablation) already succeeded or needs a 1-line fix!

## Strict Rules
- **BE FAST AND SURGICAL (600s budget!):** Do NOT rewrite from scratch or over-analyze. Verify build (`make -C [REDACTED_SECRET:unix_home_path]/Projects/tidepool`), pass `self_test`, measure `Eq. 10 R_ret`, run the controlled 30s/arm interleaved pilot (`stage3b_v25_pilot/`), run at most a `<= 60s` ablation if `G2` still gaps AR, and IMMEDIATELY write all 3 deliverables cleanly!
- **ZERO EM DASHES (`\u2014`)** in ALL markdown deliverables!
- **WEIGHTS=0 in `expedition/`** and `tidepool/` (only small JSON/log/report outputs; no checkpoints in git).
- **NO CLAUDE (`H4`), NO bare `assert`s** in any Python helper.

## Exact Steps
1. Build `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` cleanly (`make -C [REDACTED_SECRET:unix_home_path]/Projects/tidepool`), fixing any minor compile warnings/errors in `model.hpp`/`config.hpp`/`v25.hpp`.
2. Run `./tidepool --self-test` (or the exact v2.5 self-test flag in `main.cpp` / `self_test_v2.hpp`) and confirm 100% PASS (including `TwinHead`, `Engram` causality/no-leak, `Sigsoftmax`, `V4-1` pressure, `V4-2` SIMD cert, `V4-5` slot-22 decoupling).
3. Run the `Eq. 10 R_ret` gradient retention diagnostic (comparing v2.4 fixed `GF(16)` baseline `0.381105` vs v2.5 `TwinHead` + `Sigsoftmax`!).
4. Run the controlled **30s/arm interleaved pilot** (`stage3b_v25_pilot/` - AR baseline vs Tidepool v2.5, same corpus/seed/budget as v2.4's `33,683` vs `26,398 sites/s`, `4.840` vs `2.515` Val BPB), AND if `G2` still gaps AR, run a quick **2x2 ablation** isolating `TwinHead`, `Engram`, and `Sigsoftmax` (<= 20s/arm, total <= 120s)!
5. Write ALL THREE deliverables (`0` em dashes, verified via `rg -c $'\xe2\x80\x94'` returning 0):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W25_LPI239_TIDEPOOL_V25_PILOT.md` (full `G1..G6` table vs v2.4 & AR, `Eq. 10 R_ret` before/after, ablation numbers, clear verdict `GO_TO_220S` or `NEXT_STRUCTURAL_PEEL`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_TIDEPOOL_V25_PILOT.md` (mandatory `SOP-25 x SOP-27` Why-Peel with `T1-T4` sieve).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V25_PILOT.md` (`<=20L`, `0` em dashes: verdict, `G1..G6`, `R_ret` delta, ablation deltas, exact next step).
