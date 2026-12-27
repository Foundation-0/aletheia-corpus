# NANO SHIP RECEIPT: LPI407 bio-threshold ML transfer study

- Status: SHIPPED
- PR: https://github.com/Moissanite-Labs/weft-loom/pull/75 (#75)
- Repo: Moissanite-Labs/weft-loom
- Branch: studies/bio-threshold-ml-transfer
- Base: main (origin/main clean at 1850e13 before branch)
- Commit SHA: a3f9f500faf3ebcc158cf8ae3c55bb1eaecc7b44
- Commit message: Add epidemic-threshold, self-training ceiling, and expert-pool transfer study

## Staging verification
- 42 files committed under studies/bio-threshold-ml-transfer/ (41 in SHA256SUMS + SHA256SUMS itself)
- sha256sum -c SHA256SUMS in staged dir: 41/41 OK, RC=0
- git status: only studies/bio-threshold-ml-transfer/ files, 0 outside
- 0 .lake dirs, 0 __pycache__ dirs, 0 .html files
- 0 /home/ paths, 0 em-dashes (U+2014), 0 internal IDs (V1..V20, LPI-, SOP-, CS-, Track S, AUDIT-, WHY_PEEL/WhyPeel/why_peel)

## apros gate
- Pre-post on FINDINGS.md, BIO_THRESHOLD_ML_TRANSFER_REPORT.md, README.md: 0 failures, 0 warnings each (--dupes --strict)
- PR_BODY.md pre-post gate: 0 failures, 0 warnings
- Live read-back (gh pr view 75 --json body): 0 failures, 0 warnings; body identical to draft except GitHub trailing-newline normalization
- Footer present exactly once: > Automated posting by agentic team with human oversight.

## CI checks (gh pr checks 75 --watch)
- 8/8 checks pass, including CodeQL:
  Analyze (actions), Analyze (c-cpp), Analyze (javascript-typescript), Analyze (python),
  audit-ledger-tooling, CodeQL, indexes, siliconcordat-cut-bundle

## Integrity
- Committed SHA256SUMS byte-for-byte identical to source deliverable SHA256SUMS (diff clean)

## Cleanup
- [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407 removed (chmod -R u+w && rm -rf); confirmed absent
