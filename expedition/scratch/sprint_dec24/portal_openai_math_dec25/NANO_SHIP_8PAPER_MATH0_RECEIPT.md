# NANO Ship Receipt: 8-Paper Audit to Foundation-0/math0

- PR: https://github.com/Foundation-0/math0/pull/369 (study/dec25-math-eight-paper-audit)
- Head commit: b7a626641a46674395771c43c8d3089517f7fa2c (plus mode-fix commit 1a5f026 parent)
- Directory: studies/dec25-math-eight-paper-audit/ (13 files)
- Exact checks: 6,308 (Papers 1-4) + 27,634 (Papers 5-8) + 1,532 (cross-audit) = 35,474
- Receipts: receipt_papers_1_4.json, receipt_papers_5_8.json, cross_audit_receipt.json
  (byte-identical across -I -B, -I -O -B, -I -B -W error; all RC=0)
- SHA256SUMS: 12 entries, sha256sum -c RC=0
- Hygiene: rg '/home/|SOP-|LPI-|EXP-|Track S|—' and internal-ID scan = zero matches
- apros gate (--dupes --strict): README.md, FINDINGS.md, CROSS_FAMILY_AUDIT_AND_BRAIDING.md,
  staged and live PR body all 0 failures / 0 warnings
- CI: Analyze (actions) pass, Analyze (python) pass, CodeQL pass
- Cleanup: /tmp/ship_8paper_math0 and all temp files removed
