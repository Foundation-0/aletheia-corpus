# NANO SHIP RECEIPT — PR #79 (weft-loom control-ml-transfer)

- PR URL: https://github.com/Moissanite-Labs/weft-loom/pull/79
- PR number: 79
- Repo: Moissanite-Labs/weft-loom
- Branch: `study/control-ml-transfer` (base `main`)
- Head commit SHA: `dbc8092de89d1f3d9a4da38344b0b8c9158442fb`
- Files in PR: 70 (69 payload files + `SHA256SUMS`), all under `studies/control-ml-transfer/`

## Integrity

- Source manifest: `sha256sum -c SHA256SUMS` in source deliverable: 69/69 OK
- Copy into temp clone: `sha256sum -c SHA256SUMS` in `studies/control-ml-transfer/`: 69/69 OK
- Bad-file scan (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`): 0 found
- Forbidden-content scan (host paths, internal IDs, secrets, vendor/model/CLI names): 0 hits

## Apros prose gate (`verify_apros_gate.py --dupes --strict`)

- Pre-post on staged body `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr41_body.md`: PASS, exit 0, 0 failures, 0 warnings
- Live read-back (`gh pr view 79 --json body` saved to `pr41_live_body.md`): PASS, exit 0, 0 failures, 0 warnings
- Footer `> Automated posting by agentic team with human oversight.` present exactly once in live body

## CI (`gh pr checks 79`)

All 8 checks pass:

| Check | Status | Duration |
|---|---|---|
| Analyze (actions) | pass | 34s |
| Analyze (c-cpp) | pass | 44s |
| Analyze (javascript-typescript) | pass | 58s |
| Analyze (python) | pass | 1m3s |
| CodeQL | pass | 2s |
| audit-ledger-tooling | pass | 6s |
| indexes | pass | 7s |
| siliconcordat-cut-bundle | pass | 16s |

## Cleanup

- Temp clone `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr41_weft_loom_control_ml/` removed
- `pr41_body.md` and `pr41_live_body.md` removed
- Never touched `[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/repos/weft-loom/`
- Source deliverable unmodified (read-only throughout)
