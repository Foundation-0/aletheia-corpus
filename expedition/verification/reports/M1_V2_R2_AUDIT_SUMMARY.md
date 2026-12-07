R2_AUDIT_VERDICT: CONDITIONAL
P0_raw_X: PASS — neural/val/test/stall/parity all use train-fit `Xs`; raw only B0/B1 own scaling + infer-input ([train_homing_cx.py]($HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/train_homing_cx.py:482)).
Report↔Verdict: PASS — external aligned re-derivation (1677 runs, 4×4 horizons, stall) maxdiff=0.0; promoted `B2_gru` seed2026 genuine val winner 0.7259; STALL recall@t20 0.000 vs B0 0.850 disclosed.
P1_null: PASS — shuffled null = promoted GRU/seed2026, permuted train labels on train-fit `Xs`, AUROC t4/t8 0.485/0.465; per-feature null val-selected only.
P2_tautology: PARTIAL — strict `<` chronology PASS ([train_homing_cx.py]($HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/train_homing_cx.py:130)); `test_13` still bounds-only (below).
C11_safety: PASS — k-clamp/fixed buffers, rebuilt `.so` SHA-identical, `-fanalyzer` clean, ASan+UBSan PASS (`detect_leaks=0`, sandbox LSan/ptrace only), symlink/corrupt kernel → fallback, SHA+`O_NOFOLLOW` verified.
parity: PASS — C11↔Python GRU 2.22e-16, synthetic CX 1.67e-16, FP32 p/score 0.00439/0.00878 ≤0.015/0.03; `-I -S -B` zero third-party; 15/15 tests, SHA256SUMS 10/10.
KG-1: PASS (8382/1528, disjoint strict-chronological); KG-2: PASS (+0.0662/+0.1000 vs per-feature null 0.609/0.629); KG-3: PASS (0.0845MiB, p99 0.210ms, 0 ELF/weights in track).
DEFECTS: P1 [test_homing_cx.py]($HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py:61) never reads `test_predictions_aligned.jsonl` (only `eval_fixture` B2 AUROC), contradicting [STAGE_M1_REPORT.md]($HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/STAGE_M1_REPORT.md:59) “all verdict metrics re-derived”.
DEFECTS: P2 [test_homing_cx.py]($HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py:192) `test_13` asserts only 0≤recall≤1/FPR≤cap (guaranteed by its own helper); actual recall@FPR10 t8/t20 = 0.0/0.0 yet passes — pin expected values.
No P0 defects; fix P1/P2 test-coverage overclaims to upgrade to PASS.
