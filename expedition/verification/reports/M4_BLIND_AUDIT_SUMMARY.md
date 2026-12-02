Held-out test (macro-F1, real n=551 / overall n=589), L2 then L5:
- B0_keyword: 0.3010/0.3347 real, 0.2985/0.4422 overall (AUROC 0.63–0.70)
- B1_tfidf_linear (24,582 params): 0.7504/0.7863 real, 0.7433/0.8096 overall
- B2_concat_mlp (196,950 params): 0.7570/0.7949 real, 0.7414/0.8177 overall
- M4_steelman_lens (599,560 params): 0.7658/0.8243 real, 0.7569/0.8355 overall
- INT8: 0.6277 MiB, agreement 1.0 (max_abs_err 0.00832), p50 0.2303 / p99 0.315 ms
- KG-1 pass (but L5-overall 0.8726 target NOT met: 0.8355); KG-2 pass; KG-3 `pending_test_run`
- Leakage audit: train-only vocab/IDF/scaler fit confirmed; group_id split-disjoint (1,422 groups, 1 split each); ID-aligned `test_predictions_aligned.jsonl`; R5 shuffled null valid (train-only permutation, near-chance 0.313/0.352); L5_SMUGGLING real-only support=1 caveat honestly disclosed. No bare asserts (train uses `need()` guards).

DEFECTS:
- P1: `STAGE_M4_VERDICT.json` KG-3 = `pending_test_run` though `test_steelman_lens.py` (test_03 re-derives every metric) is present — stale/unclosed verification gate
- P1: KG-1 L5-overall target 0.8726 missed (0.8355) — disclosed but stage target unmet
- P2: raw `$HOME/...` absolute paths hardcoded in verdict (`int8.path`, `artifacts.*`)
- P2: `steelman_infer.py:load_int8` uses `torch.load(weights_only=False)` (mitigated by SHA256 fail-closed CLI)
- P2: B0_keyword reimplementation far below `reference_b0` (real L2 0.301 vs 0.5838) — disclosed in caveats
- P2: test abstention coverage 1.0 at tau=0.5 with acc_confident 0.798, below the 0.95 val-calibration intent
- Missing: `STAGE_M4_REPORT.md` (confirmed absent); `steelman_infer.py` and `test_steelman_lens.py` ARE present

AUDIT_VERDICT: CONDITIONAL
