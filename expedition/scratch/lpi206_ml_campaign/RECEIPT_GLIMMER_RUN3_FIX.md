# Muse Glimmer Run 3 OCR fix receipt

- Commit: `7d1bfe96fc1a547aec9ddc2bf3c1b03d97c1b0f7`
- Branch pushed: `feat/dyadic-pcwsc-schur-cathedral`.
- Offline unittest, isolated: 34 tests passed.
- Offline unittest, isolated and optimized: 34 tests passed.
- Offline unittest, isolated with warnings as errors: 34 tests passed.
- Python AST scan of scripts and tests: 0 bare asserts.
- Hygiene scan: 0 matching secrets, host paths or specified run ID; WEIGHTS=0.
- H200 launcher `--dry-run`: exit 0; job not submitted.
- BF16 runs all 12 cases; case 0 must be exact, at least 9 must be exact, and all turns must be complete and valid before quantization.
- After exact cold reload and the 16,384-token KL gate, all 12 quantized cases run.
- Quantized case 0 must be exact; at least 9 cases must be exact, within one of BF16, and at most one BF16-correct case may regress.
- Both receipts retain the paired case records and computed metrics; staging rechecks them.
- Fixtures and test image pixels were unchanged. No H200 inference was performed by this dry run.
