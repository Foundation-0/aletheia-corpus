# Ship receipt: avian operator ML transfer study

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/67
- Repo: Moissanite-Labs/weft-loom, base main
- Branch: study/avian-operator-ml-transfer
- Commit: 19aaf5a "Add collective-synchronisation operator transfer study for sequence models and decode schedules"
- Path in repo: studies/avian-operator-ml-transfer/ (16 files, lean/ and executable bits preserved)

## Verification results

- Source pre-flight: sha256sum -c SHA256SUMS 15/15 OK; zero .lake/, __pycache__/, .pyc files
- Staged copy: sha256sum -c SHA256SUMS 15/15 OK
- Source post-ship: sha256sum -c SHA256SUMS 15/15 OK (source untouched)
- Apros gate on staged README.md, FINDINGS.md, AVIAN_ML_SYNTHESIS_REPORT.md --dupes --strict: 0 failures, 0 warnings
- Apros gate on drafted PR body --dupes --strict: 0 failures, 0 warnings
- Apros gate on live PR body (read back via gh) --dupes --strict: 0 failures, 0 warnings
- Automated-posting blockquote present exactly once in live body

## CI checks on PR #67 (all pass)

- Analyze (actions): pass, 41s
- Analyze (c-cpp): pass, 44s
- Analyze (javascript-typescript): pass, 44s
- Analyze (python): pass, 1m3s
- CodeQL: pass, 2s
- audit-ledger-tooling: pass, 8s
- indexes: pass, 8s
- siliconcordat-cut-bundle: pass, 19s

## Cleanup

- Temp clone [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi394_stage2 deleted
- Temp PR body files deleted
- Deliverable source directory unmodified
