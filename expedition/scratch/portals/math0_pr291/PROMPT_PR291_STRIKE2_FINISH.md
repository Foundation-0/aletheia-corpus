# Task: Finish `math0#291` Strike 2 T3 Fidelity Audit Receipt + SOP-27 Peel (`task-69126` Continuation, `<= 300s`)

Your prior run (`task-69126`) already completed `audit_hw_t3_fidelity.py`, all 3 R4 logs (`strike2_r4_IB.log`, `strike2_r4_IOB.log`, `strike2_r4_IBW.log`), `replay_hw_endpoint.py`, `strike2_replay.log`, and `strike2_cached_interfaces.log` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/` right before the 900s deadline!

## Steps to Close Cleanly (`<= 240s`!)
1. Inspect your already-generated outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/`:
   - `strike2_r4_IB.log` (and verify identical SHA-256 across `strike2_r4_IB.log`, `strike2_r4_IOB.log`, `strike2_r4_IBW.log`!),
   - `strike2_replay.log` and `strike2_cached_interfaces.log`,
   - `pr291_repo/hasse-weil/HasseWeilRat.lean` (confirming whether ALL typeclass parameters `[Reef.Ledge]`, `[Classic.Concert]`, `[Classic.Reverie]`, `[Analytic.Generic]`, `[Reef.Jetty]`, `[Seed.Octagon]`, `[Sys.Jump]`, `[Gal.Twist]`, `[EC.Spinnaker]` are actually instantiated with ZERO leftover hidden hypotheses in `Endpoint.exists_hasAnalyticContinuation_rat`, AND confirming whether `HasseWeilRat.lean` uses ONLY standard Mathlib `WeierstrassCurve.LSeries` with genuine point-count Euler factors!).
2. Check if the GitHub Actions CI job `"Hasse–Weil over Q from 1,405 modules of bsd-further"` on `Foundation-0/math0#291` has finished yet (`gh pr checks 291 --repo Foundation-0/math0`).
3. Write:
   - Full T3 audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/STRIKE2_HW_T3_FIDELITY_AUDIT.md`
   - SOP-27 Why-Peel (`T1–T4` false-bedrock sieve on PR #291's Hasse–Weil 1,405-module extraction & `EXACT_MATCH` statement bridge): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/SOP27_WHY_PEEL_PR291_HW.md`
   - Concise `<=30`-line receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_PR291_STRIKE2_T3_FIDELITY.md` starting with **`T3_VERDICT=SOUND_GENUINE`** or **`T3_VERDICT=VACUOUS_OR_DEFECTIVE`** or **`T3_VERDICT=CONDITIONAL_PARTIAL`** (giving the exact final type of `Endpoint.exists_hasAnalyticContinuation_rat`, exact axiom replay, proof-spine milestone chain, any defects/caveats found, live CI status, and exact `3× R4` SHA-256 of `audit_hw_t3_fidelity.py`!).
4. Append the verified T3 verdict & `3× R4` SHA-256 to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` and update `EXP-Q-LPI200-MATH0-PR291-BSD` in `cartography/EXPERIMENTATION_QUEUE.md`.
