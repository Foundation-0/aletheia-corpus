# M1-v2 R2 Blinded Audit Receipt
R2_AUDIT_VERDICT: CONDITIONAL
P0_raw_X: PASS | P1_null: PASS | P2_tautology: PARTIAL
C11_safety: PASS | parity: PASS
KG-1: PASS | KG-2: PASS | KG-3: PASS
DEFECT P1: track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py:61 — never reads test_predictions_aligned.jsonl; contradicts STAGE_M1_REPORT.md:59
DEFECT P2: track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py:192 — test_13 bounds-only tautology; recall@FPR10 t8/t20=0.0/0.0 passes; pin expected values
P0 defects: NONE
SHA256(verification/reports/M1_V2_R2_AUDIT_SUMMARY.md): cd184de985bc26f9e0a6487bb475c334dd82e468bdd26d09edcfa5624925def9
