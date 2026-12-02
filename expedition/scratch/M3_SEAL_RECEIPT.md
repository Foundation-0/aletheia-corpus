# M3 SEAL RECEIPT — aletheia-operator-fingerprint (S254/EXP-Q122, run 6c7e90206b22, 2026-12-01, ZERO retrain)
Held-out test: 464 pairs (hard slice 209 pos / 170 neg); Recall@5 reported only for promoted (110 queries, gallery 147); values verbatim from STAGE_M3_VERDICT.json.
| model | params | overall AUROC | hard_auroc | hard_f1@0.5 | Recall@5 |
|---|---|---|---|---|---|
| B0_bm25_tfidf | 0 | 0.4546017450042218 | 0.3147762454264002 | 0.08733624454148471 | — |
| B1_linear_siamese (seed 2026) | 196672 | 0.9562247865653438 | 0.9618632141851956 | 0.8967254408060453 | — |
| B2_domain_adv_mlp (seed 42) | 502764 | 0.9228445445163711 | 0.9693498452012383 | 0.8956521739130435 | 0.14545454545454545 |
| M3_operator_fingerprint (seed 2026) | 1067344 | 0.7517590768364762 | 0.8032648466084998 | 0.3985239852398524 | — |
Promoted (val-only): B2_domain_adv_mlp seed 42 — 502,764 params, INT8 0.6366 MiB, p50/p99 0.617/1.539 ms, FP32↔INT8 max-abs err 0.0008606314659118652; hard F1 @ val-thr 0.721708 = 0.92 (export re-eval overall AUROC 0.9228633080026268).
KG-1 PASS (0.92286 > 0.50460, 0.96935 > 0.51478 vs B0); KG-2 PASS (hard ≥ 0.55 and ≥ best−0.01; val score 1.9096103 > B1 1.8860287 > M3 1.6035332); KG-3 PASS (|0.6075429−0.5| = 0.1075429 ≤ 0.12, parity ≤ 0.03, p99 ≤ 5 ms, INT8 ≤ 2 MiB).
Honest (Law-3): B2 overall AUROC < B1 (0.92286 vs 0.95622); retrieval weak (R@1 0.0364 / MRR 0.1155); novel M3 arch loses to both baselines; R5 null headroom only 0.0125; advisory-only — Tier-0 remains accept authority.
Verify: 12+16 tests ×3 -I (-I -B / -I -O -B / -I -B -W error) ALL PASS; audit-check --safety-scan PASS (11 files, 0 findings); SHA256SUMS 6/6 OK; WEIGHTS=0 / ELF=0 in expedition/; no code edits needed.
SHA-256: fp32 c1008a941c9d428096504ad98c13e2b7f124fa43a2c71d56ef015261d48fbc40 · int8 33c7b2c3c0ede162b80dd3d61f46dd4c2f3e10ca055ab3482b6b385b28f273fa · corpus 4ae765666990939037c7fa096022399897c500a6f30b3bafea764283a75f0d44.
Artifacts: $HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/ (weights+aligned preds) · report track-s254-aletheia-micromodels/m3_operator_fingerprint/STAGE_M3_REPORT.md · ledger verification/AUDIT_LOG.md (S254-M3-VERIFIED).
