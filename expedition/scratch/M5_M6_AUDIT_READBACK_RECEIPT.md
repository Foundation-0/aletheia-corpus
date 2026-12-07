# M5 R2 & M6 R1 Audit Extraction Receipt
- M5_R2: verdict=`fail` fmt=json_array chars=1761 P0/P1/P2_mentions=0/1/3
- M5_R2_keys: All five sealed files read. Cross-checking each R2 item against code and verdict: | 1. **P1 config SHA** — `train_lean_triage.py` `load_model` reads `config.json` bytes, then `chec
- M6_R1: verdict=`CONDITIONAL` fmt=json_array chars=2039 P0/P1/P2_mentions=0/2/1
- M6_R1_keys: All five files read. Audit complete — checklist items verified against the shipped verdict and code. | AUDIT_VERDICT: CONDITIONAL | 1) Leakage/promotion CLEAN: group_id disjointness fail-closed across all split pairs (tr
- M6_verdict_keys: ['conf_tau', 'corpus_sha256', 'generated_utc', 'int8_fp32', 'int8_mib', 'kg', 'latency_ms', 'metric_definitions', 'models', 'n_test', 'n_train', 'n_val']
- M6_winner: ? | kill_gates: 
- M6_dir (8): .pytest_cache (64B), STAGE_M6_VERDICT.json (9557B), build_oracle_corpus.py (44522B), dataset_manifest.json (4182B), oracle_infer.py (7402B), test_build_oracle_c
- HF_M6_dir (6): SHA256SUMS (534B), config.json (67326B), data (102B), model_fp32.json (8744549B), model_int8.json (557483B), test_predictions_aligned.jsonl (368067B)
- SHA256 M5_R2_AUDIT_SUMMARY.md=1ecb0a3216cf4e59 M6_BLIND_AUDIT_SUMMARY.md=b1e50c6aa9833cbf
