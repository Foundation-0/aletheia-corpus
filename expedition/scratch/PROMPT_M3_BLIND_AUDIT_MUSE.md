Work strictly as ONE agent; NEVER invoke workflow/subagent tools.

# Task: Blinded Adversarial Audit — M3 (`aletheia-operator-fingerprint`)

Read the following files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m3_operator_fingerprint/`:
1. `STAGE_M3_REPORT.md`
2. `STAGE_M3_VERDICT.json`
3. `train_operator_v2.py` (or active trainer file)
4. `operator_infer.py`
5. `test_operator_fingerprint.py` (if present)

## Adversarial Audit Checklist
1. **Extract Exact 4-Model Held-Out `test` Numbers from `STAGE_M3_VERDICT.json`:** `B0_bm25_tfidf`, `B1_linear_siamese`, `B2_domain_adv_mlp`, `M3_operator_fingerprint` — overall pair AUROC/PR-AUC, **hard Law-5 anti-smuggling slice AUROC/F1** (`cross_domain_bridge` vs `hard_smuggling_neg`, vs BM25's `0.0517`), unseen anchor (`155`) retrieval `Recall@1`/`Recall@5`/`MRR`, lexical-overlap Pearson `r` on negatives, params, INT8 MiB, CPU p50/p99 ms, INT8 cosine `max_abs_err`, and `KG-1..KG-3` verdicts!
2. **Zero Leakage & Exact Alignment Audit:** Verify train-only vocab/scalers, strict portal/track split disjointness, explicit ID-aligned pair scoring (`test_predictions_aligned.jsonl`), and valid same-architecture `R5` shuffled-label null (never test-fit!).
3. **Code, INT8 Parity & Test Audit:** Check `operator_infer.py` (`O_NOFOLLOW` + SHA-256 verification, zero GPU, exact INT8 cosine equations vs FP32), `test_operator_fingerprint.py` (aligned re-derivation, `0` bare asserts, `0` tautologies), and consistency between `STAGE_M3_REPORT.md` and `STAGE_M3_VERDICT.json`.

## Required Output (<= 16 terse lines)
End with:
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Exact 4-model held-out test table (overall AUROC, hard smuggling AUROC/F1, Recall@5, neg Pearson `r`) + params / INT8 MiB / p50-p99 ms / `KG-1..KG-3`
- Exact list of ALL P0/P1/P2 defects (`file:line` + 1-line fix), or `DEFECTS: NONE`.
