# Task: Blinded R2 Re-Audit of Final M4 (`aletheia-steelman-lens`)

Use ONLY parallel `read_file` calls (never bash/write tools). Read the final sealed files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m4_steelman_lens/`:
1. `STAGE_M4_REPORT.md`
2. `STAGE_M4_VERDICT.json`
3. `train_steelman.py`
4. `steelman_infer.py`
5. `test_steelman_lens.py`

## R2 Scientific Rigor Checklist
1. **Report ↔ Verdict ↔ Code Consistency:** Verify EVERY number in `STAGE_M4_REPORT.md` matches `STAGE_M4_VERDICT.json` (`599,560` params, `0.6277 MiB` INT8 `agree=1.0`, `0.2303/0.315 ms`, real L2/L5 `0.7658/0.8243`, overall `0.7569/0.8355`, beating `B0`/`B1`/`B2` on both heads, honest disclosure of `L5-overall 0.8355 < 0.8726` stretch miss, real-only `L5_SMUGGLING support=1`, `abstain coverage=1.0 @ tau=0.5`, and `B0` reference vs reimpl).
2. **All R1 P1/P2 Fixes Closed:** Verify `KG-3 PASS` updated, zero raw `/home/` paths in verdict/code, safe checkpoint loading (zero unsafe `weights_only=False` pickle risk!), `O_NOFOLLOW` + SHA-256 verification.
3. **Aligned Re-Derivation & R5 Controls:** Confirm `test_steelman_lens.py` re-derives verdict metrics from `test_predictions_aligned.jsonl` (`<= 1e-4`), checks valid same-architecture `R5` shuffled-label null & corrupted-SHA fail-closed, zero bare `assert`s.

## Required Output (<= 15 terse lines)
End with:
- `R2_AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Exact check statuses (`consistency`, `r1_fixes_closed`, `aligned_rederivation`, `int8_safety`, `r5_controls`, `doc_rigor`)
- Explicit list of ALL remaining defects (P0/P1/P2 + file:line) or `DEFECTS: NONE`.
