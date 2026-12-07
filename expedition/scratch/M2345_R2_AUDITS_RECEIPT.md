# M2/M3/M4/M5 R2 blinded-audit receipt — 2026-12-01 · pure-Python extraction (0.03 s), zero code/verdict edits
Sources: scratch/M2_V2_R2_AUDIT_vibe.log · scratch/M3_R2_AUDIT_vibe.log · scratch/M4_R2_AUDIT_vibe.log · scratch/M5_BLIND_AUDIT_muse.log
M2-v2: PASS | consistency=PASS zero_leakage=PASS aligned_rederivation=PASS int8_safety=PASS r5_controls=PASS doc_rigor=PASS
M2-v2 DEFECTS: P2 train_vacuity_v2.py:423 — final fail-closed gate treats recorded KG-1 PARTIAL (pass:false) as fatal; verdict written beforehand, trainer rc non-zero on sealed config
M3: PASS | consistency=PASS zero_leakage=PASS aligned_rederivation=PASS int8_safety=PASS r5_controls=PASS doc_rigor=PASS
M3 DEFECTS: NONE blocking; P2 notes: train_operator_v2.py:load_data — portal/track disjointness not re-enforced in the 5 sealed files; R5 null headroom 0.01246 (disclosed, STAGE_M3_REPORT.md §10.4)
M4: PASS | consistency=PASS zero_leakage=not-reported (r1_fixes_closed=PASS) aligned_rederivation=PASS int8_safety=PASS r5_controls=PASS doc_rigor=PASS
M4 DEFECTS: NONE
M5: CONDITIONAL | consistency=PASS zero_leakage=CONDITIONAL aligned_rederivation=PASS int8_safety=CONDITIONAL r5_controls=PASS doc_rigor=CONDITIONAL
M5 DEFECTS: P1 train_lean_triage.py:227-234 (config.json hash never verified vs SHA256SUMS); P2 train_lean_triage.py:71-74 + test_lean_triage.py:229-231 (file-level disjointness unverified); P2 train_lean_triage.py:298 + test_lean_triage.py:174 (max_abs_err tier-probs only); P2 train_lean_triage.py:34-41 + test_lean_triage.py:233 (R5 quarantine self-certified, no independent oracle)
SHA256 a5fffa6e885ae144f279ec4dbb90fe529736a260b8320833068b4f4fac66daa0 verification/reports/M2_V2_R2_AUDIT_SUMMARY.md
SHA256 a9f5abfa71210b8b96573f1e03051d1e6679cd7e1d3e0793996c82b9f638524e verification/reports/M3_R2_AUDIT_SUMMARY.md
SHA256 6a2b9c4cc196940a8ed211642c3575f698efb185b02d48d39636a9dfb27ee668 verification/reports/M4_R2_AUDIT_SUMMARY.md
SHA256 dcf46dacaa251ade8c9dafc5263262a799f0525d908c2b7c6e95c65690010181 verification/reports/M5_BLIND_AUDIT_SUMMARY.md
