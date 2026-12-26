# Ledger Seal & Cleanup Brief — LPI-357 Stage-1 ML Strikes (ML-1..ML-4) + PRs weft#560 & kernels#46

**STRICT H4 / ZERO LOCAL GPU / ZERO CORPUS PUSH:** Zero Claude usage. Do NOT run `aletheia-corpus` compile/push yet (wait until Strike ML-5 finishes so we never snapshot mid-run!). Do NOT touch `chabi/`. Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.

## Sources (read concisely to verify exact hashes and numbers)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1_metriplectic_m3/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1v2_peel_repair/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml2_industrial_mfg/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml3_compiled_kernels/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml4_cayley_lattice/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/PR_A_KERNELS_RECEIPT.md` (PR `https://github.com/Moissanite-Labs/kernels/pull/46`, commit `ab46b4d0db86`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/PR_B_WEFT_RECEIPT.md` (PR `https://github.com/Moissanite-Labs/weft/pull/560`, commit `abfa6f69df85`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kaizen_delta_26_FINDINGS.md`
- Preregistration SHA-256 of `BRIEF_STRIKE_ML4_CAYLEY_LATTICE.md`: `bdf3908eba739d0d01a97182024045d78c5e877c70b655df6f72bb80167da337`
- Also compute & record SHA-256 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/BRIEF_STRIKE_ML5_FULL_LAYER_CAYLEY.md`.

## Tasks
1. **Update `cartography/EXPERIMENTATION_QUEUE.md`:**
   - Update rows 64 (`EXP-Q-LPI360-METRIPLECTIC-ML`), 65 (`EXP-Q-LPI361-INDUSTRIAL-ML`), and 66 (`EXP-Q-LPI361BC-MANUFACTURING-ML`) from `TBD` to `DONE` (`FALSIFIED` / `STAGE1_SEALED`, citing exact R4 hashes, `kaizen-delta-26` confound diagnoses, and `ML-4` `99.41%` perpendicular bulk-error proof).
   - Update row 62 (`EXP-Q-LPI357-ML-BUILD-QUEUE`) with Stage-1 completions (`ML-1`..`ML-4`), shipped PRs `Moissanite-Labs/kernels#46` and `Moissanite-Labs/weft#560`, and active `$0` CPU follow-up `ML-5` (Data-Free Quartic-Cayley Bilateral Gauge at Full Layer Scale, with prereg SHA-256).
   - Verify open WIP count stays strictly `<= 25` (`epistemic_health_check.py`).
2. **Update `cartography/PI_IDEAS_LEDGER.md`:**
   - Append concise verified entries for `LPI-357` Stage-1 ML wave (`ML-1`, `ML-1v2`, `ML-2`, `ML-3`, `ML-4`, plus `ML-5` dispatched), linking exact `FINDINGS.md` paths, R4 SHA-256 hashes, shipped PRs `kernels#46` & `weft#560`, and the 4-way post-rounding invariant-break + `99.41%` perpendicular router-error `SOP-25` discoveries. Keep `LPI-357` `ALIVE` (pending Stage-2 GPU runs & `ML-5`).
3. **Update `verification/AUDIT_LOG.md`:**
   - Append structured audit entries for `ML-1`, `ML-1v2`, `ML-2`, `ML-3`, `ML-4` (prereg `bdf3908eba73...` + verdict), `ML-5` preregistration SHA-256, `Moissanite-Labs/kernels#46`, `Moissanite-Labs/weft#560`, and `kaizen-delta-26` (`4f47c49ac7ef`). Note the exact evidence correction on `weft#560` (W4A8 drift `-4.2%` vs RMSNorm, `-21.0%` vs `RMSNorm+BoundedLLG`).
4. **Update `cartography/UPSTREAM_PR_QUEUE.md`:**
   - Record `Moissanite-Labs/kernels#46` (`OPEN`, `ab46b4d0db86`) and `Moissanite-Labs/weft#560` (`OPEN`, `abfa6f69df85`), plus benchmark-only note for `ML-2`/`ML-4` (`Moissanite-Labs/quant` — hold until `ML-5` concludes so we can bundle full-layer Quartic-Cayley if it wins!).
5. **Cleanup Stale Mid-Run Junk Flagged by `kaizen-delta-26`:**
   - Delete ONLY stale temporary/paywall junk inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/`: `ml3_devin_fusion.log`, `ml3_devin_swe21.log`, and any `.trial_verify.json` or empty `mode*.stderr` files if present (NEVER delete any `FINDINGS.md`, `results_*.json`, `r4.*`, `run_*.py`, `*.c`, `PR_*`, or `BRIEF_*`!).
   - Reconcile the Modal H200 rate note in `cartography/crystals/coordinator_crystal.md` if needed (ensure `coordinator_crystal.md` stays `<= 32768 B` and `crystal_formula_check.py` passes `4/4`!).
6. **Verify Health Gates:**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` (must be `4/4 PASS`) and `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (must be `HEALTHY`, `alerts=0`).
   - Write a `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/LEDGER_SEAL_ML1_ML4_RECEIPT.md`.
