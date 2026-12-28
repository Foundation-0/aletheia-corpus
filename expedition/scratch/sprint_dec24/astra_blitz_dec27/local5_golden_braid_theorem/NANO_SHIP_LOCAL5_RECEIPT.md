# NANO SHIP RECEIPT: Local5 Golden Return Grids

- Date: 2026-12-27
- Target repo: Foundation-0/math0
- PR: #387 https://github.com/Foundation-0/math0/pull/387
- Branch: study/golden-return-grids (from main)
- Commit: 4007bb6 "Add golden return grids exact Smith factors and Lean proofs"
- Path: studies/golden-return-grids/
- Files committed: 10 (9 checksummed files + SHA256SUMS itself)

## Integrity

- Source deliverable SHA256SUMS: 9/9 OK (before copy, after copy, via git archive of HEAD, and after all steps).
- Source deliverable untouched: final sha256sum -c re-run, 9/9 OK.
- No .lake/, __pycache__/, .pyc, .o, .html, host paths, or internal IDs in deliverable (grep clean).
- git add -f used; all 10 files staged despite repo .gitignore rules.

## Prose gate (verify_apros_gate.py --dupes --strict)

- Local draft /tmp/pr49_golden_body.md: PASS, 0 failures, 0 warnings, exit 0.
- Live PR body /tmp/pr49_golden_live.md: PASS, 0 failures, 0 warnings, exit 0.
- Automated posting line present exactly once in live body.

## CI (gh pr checks 387 --watch)

- Analyze (actions): pass (42s)
- Analyze (python): pass (1m32s)
- CodeQL: pass (3s)

## Cleanup

- Removed [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr49_math0_golden/
- Removed /tmp/pr49_golden_body.md, /tmp/pr49_golden_live.md, /tmp/verify_archive/
