Work strictly as ONE agent; NEVER invoke workflow/subagent tools.

# Task: Blinded Adversarial Audit — M2-v2 (`aletheia-vacuity-radar`)

Read the following files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m2_vacuity_radar/`:
1. `STAGE_M2_VERDICT.json` (brand-new v2 verdict metrics & kill gates)
2. `train_vacuity_v2.py` (clean-slate v2 trainer, ID-aligned evaluation, R5 null, INT8 export)
3. `vacuity_infer.py` (INT8 CLI inference, SHA-256 + `O_NOFOLLOW` load)
4. `test_vacuity_radar.py` (test suite & aligned re-derivation checks)
5. `STAGE_M2_REPORT.md` (check if stale vs `STAGE_M2_VERDICT.json`)

## Adversarial Audit Checklist
1. **Extract Exact 4-Model Held-Out `test` Numbers from `STAGE_M2_VERDICT.json`:** `B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar` — overall macro-F1/AUROC, `obfuscated` recall/precision/F1, **aligned held-out `real_audit_catch` (`n=64`) recall/F1**, `real_clean` FPR, Top-3 line-span hit rate, params, INT8 MiB, CPU p50/p99 ms, INT8 agreement, and `KG-1..KG-3` verdicts!
2. **Zero Leakage & Exact Alignment Audit:** Confirm `train_vacuity_v2.py` fits vocab/scalers strictly on `train` only, verifies disjoint `track_group` splits, computes ALL slice metrics from explicit ID-aligned dicts (fixing the M2-v1 positional slice bug!), and exports `test_predictions_aligned.jsonl`.
3. **Why Verification Stalled / Remaining Defects:** Check exact schema/API mismatches between `train_vacuity_v2.py`, `vacuity_infer.py`, `test_vacuity_radar.py`, and `STAGE_M2_REPORT.md`, plus any P0/P1/P2 bugs, bare `assert`s, or raw `/home/` paths.

## Required Output (<= 16 terse lines)
End with:
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Exact 4-model held-out test table (overall, `obfuscated`, `real_audit_catch n=64`, `real_clean` FPR, Top-3 line hit) + params / INT8 MiB / p50-p99 ms / `KG-1..KG-3`
- Exact list of ALL P0/P1/P2 defects (`file:line` + 1-line fix), or `DEFECTS: NONE`.
