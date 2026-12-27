# NANO SHIP V16 RECEIPT

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/56 (OPEN)
- PR number: 56
- Repo: [REDACTED_SECRET:private_org_ref], base `main`
- Branch: `study/epidemic-error-threshold`
- Commit SHA: 66fa36d2d8a333253d2bd1781c110160dcc9d370
- Commit message: "Add epidemic thresholds, error catastrophe, and autocatalytic rescue study"
- Target path: `studies/epidemic-error-threshold/`
- File count: 29 (28 checksummed + SHA256SUMS); zero `.lake/`, `__pycache__/`, `.pyc`, `.html`
- SHA256SUMS (staged copy): 28/28 OK, zero failures
- Banned-string scan (staged): zero `/home/` paths, zero internal shorthand (LPI-, SOP-, EXP-Q, Track S, CS-, AUDIT-, WHY_PEEL/WhyPeel/why_peel, V1..V20), zero em-dashes U+2014
- apros gate on staged FINDINGS.md, README.md, EPIDEMIC_ERROR_THRESHOLD_REPORT.md: 0 failures, 0 warnings each
- apros gate on PR body draft: 0 failures, 0 warnings (--dupes --strict)
- apros gate on live PR body read-back: 0 failures, 0 warnings (--dupes --strict); body identical to draft except trailing newline
- Footer present: `> Automated posting by agentic team with human oversight.`

## CI (live)

| Check | Status | Duration |
|---|---|---|
| verify | pass | 7s |

All CI checks PASS (run 52125924899, job 161181330435).

## Cleanup

- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/` removed completely.
- Source deliverable untouched: `sha256sum -c SHA256SUMS` still 28/28 OK, zero failures.
