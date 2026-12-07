# Task: Blinded Independent Adversarial Audit — M4 (`aletheia-steelman-lens`)

Use ONLY parallel `read_file` calls (never bash/write tools). Read the following files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m4_steelman_lens/`:
1. `STAGE_M4_VERDICT.json`
2. `train_steelman.py`
3. `steelman_infer.py` (if present)
4. `test_steelman_lens.py` (if present)
5. `dataset_manifest.json` (lines 1–80)

## Adversarial Audit Checklist
1. **Extract Exact 4-Model Held-Out `test` Numbers from `STAGE_M4_VERDICT.json`:** `B0_keyword`, `B1_tfidf_linear`, `B2_concat_mlp`, `M4_steelman_lens` — both `real_expedition`-only AND `overall` slices for Head 1 (`L2` Law-2 Fault Diagnosis) & Head 2 (`L5` Law-5 Scope Integrity) macro-F1/AUROC, params, INT8 MiB, CPU p50/p99 ms, INT8↔FP32 agreement, and `KG-1..KG-3` verdicts!
2. **Zero Leakage & Alignment Audit:** Confirm train-only vocab/scalers, strict `group_id` split disjointness, explicit ID-aligned scoring (`test_predictions_aligned.jsonl`), valid same-architecture `R5` shuffled-label null (never test-fit!), and honest reporting of the real-only `L5_SMUGGLING` support=1 caveat.
3. **Code, INT8 Parity & Missing Artifacts:** List exact missing artifacts (e.g. `STAGE_M4_REPORT.md` / `steelman_infer.py` / `test_steelman_lens.py`), P0/P1/P2 defects (`file:line` + 1-line fix), bare `assert`s, or raw `/home/` paths.

## Required Output (<= 15 terse lines)
End with:
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Exact 4-model held-out test summary (`real` & `overall` L2/L5 macro-F1) + params / INT8 MiB / p50-p99 ms / `KG-1..KG-3`
- Explicit list of ALL P0/P1/P2 defects & missing files, or `DEFECTS: NONE`.
