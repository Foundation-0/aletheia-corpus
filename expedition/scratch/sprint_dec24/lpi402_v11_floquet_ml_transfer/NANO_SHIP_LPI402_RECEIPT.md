# Nano Ship Receipt: LPI402 Floquet ML Transfer Study

## PR

- URL: https://github.com/Moissanite-Labs/weft-loom/pull/70
- Number: 70
- Base: `main`
- Head branch: `study/floquet-gyroscopic-ml-transfer`
- Head commit: `74c866c8db74e0f3720c010d5131b67b326189b6`
- Commit message: "Add Floquet and gyroscopic operator transfer study for learning and games"

## Staged content

- Target folder: `studies/floquet-gyroscopic-ml-transfer/` in `Moissanite-Labs/weft-loom`
- File count: 28 (27 payload files + `SHA256SUMS`; includes `lean/` subdirectory)
- `sha256sum -c SHA256SUMS` in staged folder: 27/27 OK, zero failures
- Zero `.lake/`, `__pycache__/`, `.pyc`, `.html` files under the target folder
- Leak scan on staged files: zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20`), zero em-dashes (U+2014)

## Prose gate (`verify_apros_gate.py --dupes --strict`)

| Target | Result |
|---|---|
| Staged `FINDINGS.md` | 0 failures, 0 warnings |
| Staged `README.md` | 0 failures, 0 warnings |
| Staged `FLOQUET_ML_TRANSFER_REPORT.md` | 0 failures, 0 warnings |
| Draft PR body (`PR_BODY.md`) | 0 failures, 0 warnings |
| Live read-back (`gh pr view 70 --json body`) | 0 failures, 0 warnings; byte-identical to draft except trailing newline |

## Live CI checks on commit `74c866c`

| Check | Conclusion |
|---|---|
| Analyze (actions) | success |
| Analyze (c-cpp) | success |
| Analyze (javascript-typescript) | success |
| Analyze (python) | success |
| audit-ledger-tooling | success |
| CodeQL | success |
| indexes | success |
| siliconcordat-cut-bundle | success |

## Cleanup and source integrity

- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402` removed (`rm -rf`, confirmed absent); no temp clone remains.
- Source deliverable untouched: re-ran `sha256sum -c SHA256SUMS` in the source directory after shipping, 27/27 OK, file count unchanged at 28.
