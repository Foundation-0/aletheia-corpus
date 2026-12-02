Blinded read-only audit complete (5 files read via parallel `read_file` only). Cross-checks: report↔verdict numbers agree; trainer↔shipped artifacts do not.

**4-model held-out test (464 pairs: 209 bridge / 170 hard-smug / 85 easy; 155 unseen anchors):**
- `B0_bm25_tfidf`: AUROC 0.2490, PR-AUC 0.3615 | hard AUROC 0.0517 / F1 0.7109 | R@1 0.4774, R@5 0.8258, MRR 0.6310 | neg r 0.826 | params —
- `B1_linear_siamese`: AUROC 0.8721, PR-AUC 0.8569 | hard 0.9004 / 0.8258 | R@5 0.6968 | neg r −0.256 | 2,077,056
- `B2_domain_adv_mlp`: AUROC 0.9515, PR-AUC 0.8685 | hard 0.9392 / 0.9128 | R@5 0.7032 | neg r −0.251 | 5,232,764
- `M3_operator_fingerprint`: AUROC 0.8567, PR-AUC 0.7990 | hard 0.8057 / 0.7809 | R@5 0.6581 | neg r 0.469 | 1,365,341
- INT8 5.824 MiB (6,107,271 B) | CPU p50 0.885 / p99 3.167 ms | INT8↔FP32 max_abs_err 0.00121 | **KG-1 FAIL, KG-2 PASS, KG-3 FAIL**

**Leakage/alignment:** train-only IDF/vocab fit confirmed (`train_operator_v2.py:200`); R5 null shuffles train labels only, never test-fit; ID-aligned `test_predictions_aligned.jsonl` written. **Hygiene:** `O_NOFOLLOW`+SHA-256+`weights_only=True` present; zero bare asserts; INT8 quant/dequant equations exact.

**DEFECTS:**
- P0 `train_operator_v2.py:397-405` vs `STAGE_M3_VERDICT.json`: shipped verdict schema (`test_table`/`kg1..3`, 779 anchors, latency n=465) is not what the shipped trainer writes (`models`/`kg_gates`, 718 anchors, n=200) — verdict not reproducible by shipped code.
- P0 `test_operator_fingerprint.py:64,78,105,175,201`: tests keyed to absent verdict keys (`dataset`, `models`, 718/147 anchors); `test_07` asserts |R5−0.5|≤0.12 but shipped R5 hard AUROC = 0.7873 — suite cannot pass against shipped VERDICT.json.
- P0 gate definitions diverge: code `train_operator_v2.py:373-383` (INT8 ≤4.0 MiB, M3 hard ≥ B2 hard) vs report KG-1..3 (≤20 MiB, gates on promoted B2); M3 fails code KG-2 (0.8057 < 0.9392) and KG-3 (5.824 > 4.0 MiB).
- P1 `STAGE_M3_REPORT.md:3`: "peak RAM 1.674 GiB (< 1.5)" contradicts `"ram_guard_met": false`.
- P1 calibration mismatch: code meta `t_unrelated 0.10 / op_conf_min 0.35` (`train_operator_v2.py:331`) vs verdict `0.2457 / 0.4`; verdict cites `test_predictions_promoted.json`, code writes `test_predictions_aligned.jsonl`.
- P2 R5 shuffled null does not collapse (hard AUROC 0.7873 vs 0.50) — unresolved Law-5 signal/leak suspicion, honestly flagged KG-3 FAIL.

AUDIT_VERDICT: FAIL
