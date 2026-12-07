# Task: Blinded R2 Re-Audit of Final M2-v2 (`aletheia-vacuity-radar`)

Use ONLY parallel `read_file` calls (never bash/write tools). Read the final sealed files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m2_vacuity_radar/`:
1. `STAGE_M2_REPORT.md`
2. `STAGE_M2_VERDICT.json`
3. `train_vacuity_v2.py`
4. `vacuity_infer.py`
5. `test_vacuity_radar.py`
6. `dataset_manifest.json` (lines 1–80)

## R2 Scientific Rigor Checklist
1. **Report ↔ Verdict ↔ Code Consistency:** Verify EVERY number in `STAGE_M2_REPORT.md` matches `STAGE_M2_VERDICT.json` exactly (`M2` overall F1 `0.9109` / AUROC `0.9928`, obfuscated F1 `0.8709` / P `0.8075` / R `0.9451`, aligned `real_audit_catch n=64` F1 `0.7425`, `0.6592 MiB` INT8, `3.06/7.23 ms`, `KG-1` honest `FAIL/PARTIAL` on `obf-P 0.8075 < 0.85`).
2. **Zero Leakage & Honest Alignment:** Confirm strict `track_group` disjointness across `train`/`val`/`test`, train-only vocab/scalers, zero test-peeking on thresholds (val-only check), and that `test_vacuity_radar.py` actually re-derives every verdict metric from `test_predictions_aligned.jsonl` (`<= 1e-4`).
3. **INT8 Parity, Safety, & R5 Controls:** Verify `vacuity_infer.py` (`O_NOFOLLOW` + SHA-256 + safe loading, zero `weights_only=False` pickle risk), genuine R5 controls (same-architecture shuffled-label null, corrupted SHA fail-closed), zero bare `assert`s, zero raw `/home/` paths, and thorough documentation of limitations & reproducibility.

## Required Output (<= 15 terse lines)
End with:
- `R2_AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Status of each check (`consistency`, `zero_leakage`, `aligned_rederivation`, `int8_safety`, `r5_controls`, `doc_rigor`)
- Explicit list of ALL remaining defects (P0/P1/P2 + file:line) or `DEFECTS: NONE`.
