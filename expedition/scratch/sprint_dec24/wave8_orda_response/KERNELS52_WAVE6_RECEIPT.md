# KERNELS#52 Wave 6 Receipt
- Comment URL: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8107004047 (posted by ahrazzle, 2026-12-27T00:03:14Z).
- Issue #52 confirmed as issue (not PR); disclosure footer already in thread 5x, not duplicated.
- Staged: kernels52_wave6_comment.md; live body byte-identical (2,596 bytes, exact match).
- Local gate `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings (PASS, exit 0).
- Live read-back gate (gh api body, live_wave6_comment.md): 0 failures, 0 warnings (PASS, exit 0).
- Numbers verbatim from FINDINGS_WHY_PEEL.md, spark_x26_v2_release/FINDINGS.md, FINDINGS_CDQI_1M_GPU.md, HOLOSPHERE31_R2_RECEIPT.md, KERNELS59_REVIEW_RECEIPT.md.
- Deviations from brief: dropped "unrotated" before LUT4 (receipts show Tier 1 rotates non-down_proj W4: rotate_h64_other_w4=True); Target B/C reference earlier numbers instead of repeating them; exact pruning figures 77.2%/76.0% and 94.0%/95.7% used instead of rounded 77%/95%.
