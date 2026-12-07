# M4 blinded audit summary (M4_R2_AUDIT_SUMMARY)

Source log: `$HOME/Projects/expedition/scratch/M4_R2_AUDIT_vibe.log` (SHA-256 `7fb845242be3acaaa8b104eb3a95f24a6ca6b54f35a08c51540bf3b63e5509e4`).
Final auditor message extracted verbatim; raw home paths normalized to `$HOME`.

R2 blinded re-audit complete — all five sealed files read and cross-checked line by line.

- **consistency:** PASS — every report number matches verdict JSON (params 599,560; INT8 0.6277 MiB, agree=1.0, p50/p99 0.2303/0.315 ms, max_err 0.008324; real 0.7658/0.8243; overall 0.7569/0.8355; all B0/B1/B2/R5 rows; M4 beats all baselines on both heads; SHAs f0527762…/5d298e8b…/627fc1ee… match).
- **r1_fixes_closed:** PASS — KG-3 sealed as PASS (28 tests ×3 modes), `$HOME`/`Path.home()` only (zero raw `/home/` paths), `load_int8` uses `O_NOFOLLOW` + `weights_only=True` (no unsafe pickle), CLI verifies SHA256SUMS before load.
- **aligned_rederivation:** PASS — `test_03` re-derives all 40 verdict metrics from `test_predictions_aligned.jsonl` at delta=1e-4 with an independent F1/AUROC implementation.
- **int8_safety:** PASS — fail-closed load path + corrupted-SHA test (`test_12`, rc=2) + missing-sums test (`test_13`); INT8 parity test (`test_07`) ties live checkpoint to verdict.
- **r5_controls:** PASS — `test_04` re-derives shuffled-null near-chance (≤0.45) and M4−null >0.15 on both heads; null uses same `DualStreamLens` architecture with permuted train labels.
- **doc_rigor:** PASS — stretch miss 0.8355<0.8726 disclosed, support=1 smuggling caveat, coverage=1.0 non-withholding abstention, B0 reimpl vs manifest reference both quoted; zero bare `assert`s in all three .py files.

R2_AUDIT_VERDICT: PASS
consistency: PASS | r1_fixes_closed: PASS | aligned_rederivation: PASS | int8_safety: PASS | r5_controls: PASS | doc_rigor: PASS
DEFECTS: NONE
