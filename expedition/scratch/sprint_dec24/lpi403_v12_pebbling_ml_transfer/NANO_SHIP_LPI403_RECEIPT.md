# NANO_SHIP_LPI403_RECEIPT

## PR
- URL: https://github.com/Moissanite-Labs/weft-loom/pull/71
- Number: 71
- Base: `main`
- Head branch: `study/reversible-pebbling-ml-transfer`
- Head commit SHA: `55e0f4eb628decaca4439b22ea85a3a1958cea8e`
- Title: Add reversible pebbling and memory-limit checkpointing transfer study

## Staged content
- Target folder: `studies/reversible-pebbling-ml-transfer/`
- File count: 29 (28 payload files + `SHA256SUMS`; `lean/` subdirectory preserved)
- `sha256sum -c SHA256SUMS`: 28/28 OK, zero failures
- Hygiene: zero `.lake/`, `__pycache__/`, `.pyc`, `.html`; zero `/home/` paths; zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`/`WhyPeel`/`why_peel`); zero `V1`..`V20` word-boundary hits; zero em-dashes (U+2014)

## verify_apros_gate.py results (all `--dupes --strict`)
- Staged files: `FINDINGS.md` PASS 0/0; `README.md` PASS 0/0; `PEBBLING_ML_TRANSFER_REPORT.md` PASS 0/0
- Draft PR body (`PR_BODY.md`): PASS 0 failures, 0 warnings (after splitting one 466-char opening paragraph)
- Live read-back (`PR_BODY_LIVE.md` fetched via `gh pr view 71 --json body`): PASS 0 failures, 0 warnings; byte-identical to draft except one trailing newline added by GitHub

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

## Cleanup and source integrity
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403` removed; temp clone no longer exists
- Source deliverable untouched: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/deliverable/` still holds 29 files, `sha256sum -c SHA256SUMS` 28/28 OK
