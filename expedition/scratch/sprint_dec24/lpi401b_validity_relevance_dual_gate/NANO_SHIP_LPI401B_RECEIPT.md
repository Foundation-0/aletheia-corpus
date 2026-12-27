# NANO SHIP RECEIPT: lpi401b validity-relevance dual-gate

## PR
- URL: https://github.com/Moissanite-Labs/weft-loom/pull/69
- Number: #69
- Title: Add validity-and-relevance dual-gated graph highway study
- Base: `main` <- head: `study/validity-relevance-dual-gate`
- Commit SHA: `8635690f1635a6658d77579b8aa2350a4b2ea957`

## Staged content
- Target folder: `studies/validity-relevance-dual-gate/` (32 files, incl. `lean/` subdirectory)
- `sha256sum -c SHA256SUMS`: 31/31 OK, zero failures
- Hygiene: zero `.lake/`, `__pycache__/`, `.pyc`, `.html`; zero `/home/` paths; zero internal shorthand IDs; zero em-dashes (U+2014)

## verify_apros_gate.py (--dupes --strict)
- Staged `FINDINGS.md`: PASS, 0 failures, 0 warnings
- Staged `README.md`: PASS, 0 failures, 0 warnings
- Staged `VALIDITY_RELEVANCE_DUAL_GATE_REPORT.md`: PASS, 0 failures, 0 warnings
- Draft `PR_BODY.md`: PASS, 0 failures, 0 warnings
- Live read-back `PR_BODY_LIVE.md` (fetched via `gh pr view 69 --json body`): PASS, 0 failures, 0 warnings; content identical to draft except GitHub-added trailing newline

## Live CI checks (all pass)
| Check | Conclusion |
|---|---|
| Analyze (actions) | pass |
| Analyze (c-cpp) | pass |
| Analyze (javascript-typescript) | pass |
| Analyze (python) | pass |
| CodeQL | pass |
| audit-ledger-tooling | pass |
| indexes | pass |
| siliconcordat-cut-bundle | pass |

## Cleanup
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b` removed (confirmed absent)
- Source deliverable untouched: re-verified `sha256sum -c SHA256SUMS` = 31/31 OK after shipping
