# M3 blinded audit summary (M3_R2_AUDIT_SUMMARY)

Source log: `$HOME/Projects/expedition/scratch/M3_R2_AUDIT_vibe.log` (SHA-256 `78854d78d95b9ca3b1fb69193e6bd9b09d1a8c75f5ab5526299e6068cf8814c0`).
Final auditor message extracted verbatim; raw home paths normalized to `$HOME`.

All five files read. Cross-checking report ↔ verdict ↔ code now complete: every transcribed number matches the verdict bit-for-bit (val scores 1.9096103371693922 / 1.8860286694932364 / 1.6035332121946295; 502,764 params; 0.6366 MiB; 0.617/1.539 ms; parity 0.0008606314659118652; hard AUROC 0.9693498452012383 / F1 0.8956521739130435 vs B0 0.3147762454264002; B1 overall 0.9562247865653438 disclosed; R@5 0.14545454545454545; M3 1,067,344 params underperforming). Code confirms IDF fit on train anchors only (`fit_tfidf(raw, atr)`), val-only seed/winner selection (test cos never used in `max` keys), R5 = same-arch (`wkind`) shuffled-label null with seed 42 / perm seed 999, aligned re-derivation at delta=1e-4 in `test_03`, single `torch.load(..., weights_only=True)`, `O_NOFOLLOW` + SHA-256 in `safe_read`/`load_bundle`, `check()` instead of bare asserts, `expanduser("~")` instead of raw `/home/`.

R2_AUDIT_VERDICT: PASS
- consistency: PASS (all report numbers == verdict, incl. disclosed B2-grid vs promoted 4th-decimal diff)
- zero_leakage: PASS (train-only IDF; val-only promotion; portal/track source disjointness delegated to out-of-scope corpus builder)
- aligned_rederivation: PASS (test_02 ID order + test_03 delta<=1e-4 from test_predictions_aligned.jsonl)
- int8_safety: PASS (O_NOFOLLOW+SHA-256, weights_only=True only, no bare asserts, no raw /home/ paths)
- r5_controls: PASS (same-arch b2 seed42 perm999, |0.60754-0.5|=0.10754<=0.12; thin 0.0125 headroom disclosed)
- doc_rigor: PASS (verdict 6,019 B as claimed; honest limitations §10 incl. B1 AUROC edge, weak R@5, M3 loss, R5 headroom)
DEFECTS: NONE blocking. P2 notes: portal/track disjointness not re-enforced within the 5 sealed files (train_operator_v2.py:load_data stores `src` but never checks it — trust in out-of-scope build_operator_corpus.py); R5 null headroom only 0.01246 (disclosed, STAGE_M3_REPORT.md §10.4).
