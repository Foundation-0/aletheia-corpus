# Blinded Pre-Publish Audit — Verdict: PASS

**Target:** `nemotron-3.5-decision-8b-spheremap-v3-lut4` · **Mode:** CPU-only, read-only, zero uploads

| # | Check | Result | Detail |
|---|-------|--------|--------|
| 1 | SHA-256 & file hygiene | PASS | 25/25 OK; 0 stray files; 0 weights in audit dir |
| 2 | License & provenance | PASS | OpenMDW-1.1 LICENSE+NOTICE present; README cites correct upstream + commit `cb83b36...` |
| 3 | YAML & external-writing gate | PASS | Valid frontmatter; apros 0F/0W on both files; 0 internal IDs, 0 `/home/`, 0 em-dashes |
| 4 | NVML telemetry & JSON | PASS | All energy fields present; whole-board disclaimer + `UNCONTROLLED_LAPTOP_NOT_CLAIMED` present and consistent |
| 5 | Claim-to-artifact reconciliation | PASS | 0 mismatches across ~80 headline numbers (params, bpp, PPL/KL/Top-k, reads/s, VRAM, energy, tensor-xray) |
| 6 | Loader & code hygiene (AST) | PASS | 26 files scanned; 0 syntax errors; 0 hardcoded `/home/` in staged `.py`; 4/4 staged `.py` compile |
| 7 | Dry-run publish | PASS | SHA256SUMS untouched (hash matches receipt); dry-run receipt = PASS on all 8 gates |

**Defects found: 0** (blocking). One minor note: 2 bare `assert`s exist in scratch-only `audit.py` (lines 5, 25) — an inventory script, not in the staged release; all staged `.py` files are clean.

**SOP-13 readiness: READY_FOR_PI_SIGNOFF**

All seven mandatory checks pass. Every headline number in README.md and FINDINGS.md reconciles exactly against the sealed JSON artifacts (quant_manifest, eval_nvml_receipt, tensor_xray_report, eval_windows). SHA-256 chain intact end-to-end. No internal IDs, host paths, or em-dashes leak into public-facing files. License and provenance chain is complete and accurate.
