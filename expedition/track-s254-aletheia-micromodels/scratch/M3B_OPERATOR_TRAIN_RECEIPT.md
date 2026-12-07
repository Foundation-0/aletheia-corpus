# M3b OPERATOR TRAIN RECEIPT
- stage M3b · CPU-only · peak RAM 1.674 GiB · elapsed 999.0s · seeds [42, 137, 2026] · 2379 pairs / 779 anchors, zero leakage, train-only vocab

| model | AUROC | PR-AUC | hard AUROC | hard F1 | R@1 | R@5 | MRR | r(cos,jac) neg |
|---|---|---|---|---|---|---|---|---|
| B0_bm25_tfidf | 0.2490 | 0.3615 | 0.0517 | 0.7109 | 0.4774 | 0.8258 | 0.6310 | 0.826 |
| B1_linear_siamese | 0.8721 | 0.8569 | 0.9004 | 0.8258 | 0.4903 | 0.6968 | 0.5884 | -0.256 |
| B2_domain_adversarial_mlp | 0.9515 | 0.8685 | 0.9392 | 0.9128 | 0.5032 | 0.7032 | 0.5899 | -0.251 |
| M3_operator_fingerprint | 0.8567 | 0.7990 | 0.8057±0.0783 | 0.7809 | 0.4473 | 0.6581 | 0.5474 | 0.469 |

- promoted B2_domain_adversarial_mlp seed None · params 5.23M · INT8 5.824 MiB · CPU p50/p99 0.88/3.17 ms · INT8 cos max_abs_err 0.00121
- KG-1 FAIL (hard lift 0.8875 vs B0 0.0517) · KG-2 PASS · KG-3 FAIL (shuffled null 0.7873)
- 3x -I pending · audit-check --safety-scan pending · R5 corrupt-SHA pending · live smoke pending
- INT8 sha256 57f9a68830a085523402c6b49d8f9c83023d71c3995f74f28d540005a7c242f6
- fp32 sha256 eb33c0ab28109f2f94ffc31540cc999b6533a89a8af5050accdd32c4eb7ed0b1
- weights: hf-releases/aletheia-micromodels/m3-operator-fingerprint/ under user home · WEIGHTS=0 in expedition · advisory only, Tier-0 veto intact
