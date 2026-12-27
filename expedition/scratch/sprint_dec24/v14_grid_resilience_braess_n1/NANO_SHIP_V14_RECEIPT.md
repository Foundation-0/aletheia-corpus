# NANO SHIP V14 RECEIPT

## PR
- URL: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/54
- Number: 54
- Repo: [REDACTED_SECRET:private_org_ref]
- Base: main
- Head branch: study/grid-resilience-braess-n1
- Head commit SHA: 2c58c4049d68758a92ff49bfd774b69614245027
- Commit message: Add exact grid resilience, Braess paradox, N-1 outage and inertia walls study

## Target folder
- Path: studies/grid-resilience-braess-n1/
- File count: 25 (24 verified by SHA256SUMS + SHA256SUMS itself)
- `sha256sum -c SHA256SUMS`: 24/24 OK, 0 failures
- Zero `.lake/`, `__pycache__/`, `.pyc`, `.html` files
- Zero `/home/` paths, zero internal shorthand (LPI-, SOP-, EXP-Q, Track S, CS-, AUDIT-, WHY_PEEL, WhyPeel, why_peel), zero V1..V20 word-boundary, zero em-dashes (U+2014)

## verify_apros_gate.py results (--dupes --strict)
- Staged FINDINGS.md: PASS, 0 failures, 0 warnings
- Staged README.md: PASS, 0 failures, 0 warnings
- Staged GRID_RESILIENCE_BRAESS_N1_REPORT.md: PASS, 0 failures, 0 warnings
- Draft PR body: PASS, 0 failures, 0 warnings
- Live read-back (PR_BODY_LIVE.md): PASS, 0 failures, 0 warnings

## Live CI checks
| Check | Status | Conclusion | Duration |
|-------|--------|------------|----------|
| verify | completed | success | 6s |

Run: https://github.com/[REDACTED_SECRET:private_org_ref]/actions/runs/52119956584/job/161162277552

## Cleanup
- [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v14: removed
- Source deliverable untouched: sha256sum -c SHA256SUMS still 24/24 OK
